module

public import Flows.Framework.Recovery.CorrectionSize
public import Flows.Framework.Recovery.MeanRecovery

/-! # Assembling the estimates for recovery -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}

/-- Common exponential rate.
Use the smaller of the initial decay rate and the one
provided by inverse contraction. -/
theorem correction_rate {C c r : ℝ} (hC : 0 < C) (hc : 0 < c) (hr : 0 < r) (hr' : r < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, 1 ≤ q →
      C*Real.exp (-c*q) ≤ 2*C*Real.exp (-d*q) ∧
      2*(C*Real.exp (C*q)) ≤ 2*C*Real.exp (2*C*q) ∧
      ∀ N j : ℕ, 2*(C*Real.exp (C*q)*r^(N+j)) ≤
        2*C*Real.exp (2*C*q-d*(N+j : ℝ)) := by
  let d := min c (-Real.log r)
  refine ⟨d,lt_min hc (neg_pos.mpr (Real.log_neg hr hr')),fun q hq => ?_⟩
  have hp : 0 ≤ q := by linarith
  have he : C*q ≤ 2*C*q := by nlinarith
  refine ⟨mul_le_mul (by linarith) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hp))
    (Real.exp_pos _).le (by positivity),?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
  intro N j
  have hl : Real.log r ≤ -d := by unfold d; linarith [min_le_right c (-Real.log r)]
  have hpow : r^(N+j) = Real.exp (((N : ℝ)+j)*Real.log r) := by
    rw [← Nat.cast_add,Real.exp_nat_mul,Real.exp_log hr]
  rw [hpow,mul_assoc C,← Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (N : ℝ)+j by positivity)]

/-- Assembly from a profile and Sobolev bounds.
Only the height regularity of the explicit sequence remains to
be supplied separately from the weighted and integrated bounds
on the original profile. -/
theorem meanInput_of_sequence {Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop}
    {C c γ : ℝ} (ha : 0 < a) (hC : 0 < C) (hc : 0 < c) (hγ : 0 < γ)
    (hr : ∀ q : ℝ, 1 ≤ q → ∀ I, Ready q I →
      ∃ U : X × (ℕ → ι) → ℝ → ℝ,
        (∀ t g J, Measurable g → (∀ z, |g z| ≤ J) → I t g = V.jointObservation U t g) ∧
        Measurable (uncurry U) ∧
        (∫ p, heightSize (U p) ∂V.E.m) ≤ C*Real.exp (-c*q) ∧
        (∀ x y, WeightedHeight (U (x,y)) a 0 (C*Real.exp (C*q))) ∧
        (∀ x z y, WeightedHeight (fun s => U (x,y) s - U (z,y) s) a 0
          (C*Real.exp (C*q)*dist x z ^ γ)) ∧
        ∀ N j, ∀ᵐ y ∂V.E.m.snd, ∃ hf : SobolevLine (V.meanSequence U N j y),
          hf.normH1 ≤ 2*(C*Real.exp (C*q))) :
    V.MeanInput Ready := by
  obtain ⟨d,hd,he⟩ := correction_rate hC hc (Real.rpow_pos_of_pos T.distortion.factor γ)
    (Real.rpow_lt_one T.distortion.factor.le T.distortion.strict hγ)
  refine ⟨a,2*C,d,ha,by positivity,hd,fun q hq I hI N => ?_⟩
  obtain ⟨U,ho,hm,hb,hw,hz,hs⟩ := hr q hq I hI
  obtain ⟨h₀,h₁,h₂⟩ := he q hq
  have hi := V.sequence_integrable ha hm hw N
  refine ⟨V.meanSequence U N,V.measurable_sequence hm N,fun j => (hi j).1,?_,?_,
    fun j => (hi j).2,(V.initial_mean_size ha.le hm hw N).trans (hb.trans h₀),?_,?_⟩
  · intro j
    filter_upwards [hs N j] with y hy
    obtain ⟨hf,hh⟩ := hy
    exact ⟨hf,hh.trans h₁⟩
  · exact fun j => Eventually.of_forall fun y => HeightBound.mono (V.sequence_weight hm hw N j y) h₁
  · exact fun j => (V.sequence_decay ha hγ (by positivity) hm hw hz N j).trans (h₂ N j)
  intro t g J hg hj
  rw [ho t g J hg hj]
  exact V.corrections_limit N (fun n => V.measurable_mean (V.measurable_transport hm n))
    (V.transported_mean_integrable ha hm hw) t hg hj
    (V.transported_mean_limit ha hγ (by positivity) hm hw hz t hg hj)

end
end Flows.Framework.YoungStructure.Realization
