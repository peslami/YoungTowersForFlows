module

public import Flows.Framework.Recovery.GroupedSobolev

/-! # Recovery from the initial plaque mean and its successive differences -/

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
variable {U : ℕ → (ℕ → ι) → ℝ → ℝ} {A B C c q : ℝ}
variable {Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop}

/-- Mean estimates for recovery.
For a starting return count `N`, the zeroth height family
represents the initial plaque mean and the others represent
successive differences. Their observation identities precede
the choice of any height partition. -/
def MeanInput (V : T.Realization) (Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop) : Prop :=
  ∃ a L d : ℝ, 0 < a ∧ 0 < L ∧ 0 < d ∧ ∀ q : ℝ, 1 ≤ q → ∀ I, Ready q I →
    ∀ N : ℕ, ∃ U : ℕ → (ℕ → ι) → ℝ → ℝ,
      (∀ j, Measurable (uncurry (U j))) ∧
      (∀ j, Integrable (uncurry (U j)) (V.E.m.snd.prod volume)) ∧
      (∀ j, ∀ᵐ y ∂V.E.m.snd, ∃ hf : SobolevLine (U j y), hf.normH1 ≤ L*Real.exp (L*q)) ∧
      (∀ j, ∀ᵐ y ∂V.E.m.snd, WeightedHeight (U j y) a
        (elapsed tail V.previousTime (N+j) y) (L*Real.exp (L*q))) ∧
      (∀ j, Integrable (fun y => heightSize (U j y)) V.E.m.snd) ∧
      (∫ y, heightSize (U 0 y) ∂V.E.m.snd) ≤ L*Real.exp (-d*q) ∧
      (∀ j : ℕ, (∫ y, heightSize (U (j+1) y) ∂V.E.m.snd) ≤
        L*Real.exp (L*q-d*(N+j : ℝ))) ∧
      ∀ (t : ℝ) (g : M → ℝ) (J : ℝ), Measurable g → (∀ x, |g x| ≤ J) →
        ∃ m : ℕ → ℝ, V.pastObservation (U 0) t g = m 0 ∧
          (∀ j, V.pastObservation (U (j+1)) t g = m (j+1) - m j) ∧
          Tendsto m atTop (𝓝 (I t g))

/-- Recovery from the mean estimates.
Choose the initial return and height multipliers using the common
decay rates. One enlarged constant controls the support, Sobolev
norm and integrated size simultaneously for all grouped labels. -/
theorem recovery_of_means (ht : T.ExponentialTail) (h : V.MeanInput Ready) :
    V.RecoveryInput Ready := by
  obtain ⟨a,L,d,ha,hL,hd,hm⟩ := h
  obtain ⟨C,c,hC,hc,he⟩ := V.recovery_piece_bounds ht ha hL hd
  obtain ⟨A,B,hp⟩ := parameters hC hc
  obtain ⟨D,hD,hu⟩ := localized_sobolev (Z := ℕ → ι)
  let R := B*(A+1)+2
  let E := C*Real.exp c*(4/c)
  let J := max R (max E (max L (D*L)))
  have hR : R ≤ J := le_max_left _ _
  have hE : E ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hJ : max L (D*L) ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have hl := (le_max_left _ _).trans hJ
  have hj := hL.trans_le hl
  refine ⟨J,c/4,hj,by positivity,fun q hq I hI => ?_⟩
  let N := ⌈A*q⌉₊
  obtain ⟨U,hM,hi,hf,hw,hs,h₀,h₁,hobs⟩ := hm q hq I hI N
  have hdata : PieceData V.E.m.snd U A B C c q :=
    ⟨hp,hq,hM,hi,fun j => (hf j).mono fun y hy => hy.choose.finite,hs,
      he B q N U hp.radius.le hq hM hw hs h₀ h₁⟩
  refine ⟨V.groupedProfiles A B q U,fun k e y => heightSize (groupedHeight A B q U k e y),
    V.grouped_identity hdata hobs,fun k e _ => hdata.grouped_integrable k e,
    fun k => (hdata.grouped_norm k).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le),?_⟩
  filter_upwards [hdata.grouped_sections hD hL hu hf] with y hy
  intro k e _
  obtain ⟨hm',hs',hg,hg'⟩ := hy k e
  have hq' : 1 ≤ q+(k : ℝ) := hq.trans (le_add_of_nonneg_right (by positivity))
  have hr : 1 ≤ R := by
    have := hp.radius
    have := hp.initial
    unfold R
    nlinarith
  have hfac : HeightFactor (groupedHeight A B q U k e y) :=
    ⟨hm',hg.finite,_,one_le_mul_of_one_le_of_one_le hr hq',hs'⟩
  obtain ⟨hπ,hval⟩ := V.recovered_eq y hfac
  refine ⟨_,hg,hπ,hval,fun s hh => hs' s ((mul_le_mul_of_nonneg_right hR
    (zero_le_one.trans hq')).trans hh.le),hg'.trans ?_,heightSize_eq hg.finite⟩
  rw [← mul_assoc]
  exact mul_le_mul ((le_max_right _ _).trans hJ)
    (Real.exp_le_exp.mpr (mul_le_mul hl (le_add_of_nonneg_right (by positivity))
      (by linarith) hj.le)) (Real.exp_pos _).le hj.le

end
end Flows.Framework.YoungStructure.Realization
