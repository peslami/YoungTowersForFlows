module

public import Flows.Framework.Recovery.SequenceRegularity

/-! # Recovery from weighted profiles at unstable origins -/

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

/-- Weighted estimates at unstable origins.
The derivative refers to a locally absolutely continuous representative
on each height line. The input itself need only agree almost everywhere
on that line. The profile represents the observation on all bounded
measurable tests at every signed time. -/
def WeightedReady (a C c γ q : ℝ) (I : ℝ → (M → ℝ) → ℝ) : Prop :=
  ∃ U : X × (ℕ → ι) → ℝ → ℝ,
    (∀ t g J, Measurable g → (∀ z, |g z| ≤ J) → I t g = V.jointObservation U t g) ∧
    Measurable (uncurry U) ∧
    (∫ p, heightSize (U p) ∂V.E.m) ≤ C*Real.exp (-c*q) ∧
    (∀ x y, WeightedHeight (U (x,y)) a 0 (C*Real.exp (C*q))) ∧
    (∀ x y, ∃ h : SobolevLine (U (x,y)),
      WeightedHeight (deriv h.value) a 0 (C*Real.exp (C*q))) ∧
    (∀ x z y, WeightedHeight (fun s => U (x,y) s - U (z,y) s) a 0
      (C*Real.exp (C*q)*dist x z ^ γ))

/-- Recovery at unstable origins.
Enlarge the common constant once for the Sobolev estimate.
The integrated smallness and the Hölder estimate retain their
original exponents before the common decay rate is chosen. -/
theorem recovery_of_weighted {C c γ : ℝ} (ht : T.ExponentialTail)
    (ha : 0 < a) (hC : 0 < C) (hc : 0 < c) (hγ : 0 < γ) :
    V.RecoveryInput (V.WeightedReady a C c γ) := by
  apply V.recovery_of_means ht
  refine V.meanInput_of_sequence ha (C := 2*C) (by positivity) hc hγ ?_
  intro q hq I hI
  obtain ⟨U,ho,hm,hi,hw,hg,he⟩ := hI
  have hq' : 0 ≤ q := by linarith
  have hle : 2*(C*Real.exp (C*q)) ≤ 2*C*Real.exp (2*C*q) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hb : C*Real.exp (C*q) ≤ 2*C*Real.exp (2*C*q) :=
    le_trans (by linarith [show 0 < C*Real.exp (C*q) by positivity]) hle
  refine ⟨U,ho,hm,hi.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le),
    fun x y => HeightBound.mono (hw x y) hb,fun x z y => HeightBound.mono (he x z y)
      (mul_le_mul_of_nonneg_right hb (by positivity)),fun N j => Eventually.of_forall fun y => ?_⟩
  obtain ⟨h,hh⟩ := V.sequence_sobolev ha hm hw hg N j y
  exact ⟨h,hh.trans (mul_le_mul_of_nonneg_left hle (by norm_num))⟩

end
end Flows.Framework.YoungStructure.Realization
