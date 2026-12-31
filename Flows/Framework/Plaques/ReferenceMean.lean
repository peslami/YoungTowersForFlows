module

public import Flows.Framework.Plaques.ReferenceIntegral

/-! # Convergence of the reference observation -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    {u : Profile X Y} {g : M → ℝ} {r : (M → ℝ) → ℝ → ℝ}
    {K R α L β C P d c q t s J : ℝ}
variable (V : T.Realization) {B : Type*} [MeasurableSpace B]
    {U : ProfileFamily B X Y} {m : Measure B}

/-- Reference mean. Apply the density formula
to the constant observable with the same exponent as the profiles.
The chosen rate is bounded by half the exponent of the delay moment. -/
theorem ReferenceBounds.mean (h : ReferenceBounds T r α R P d)
    (ht : T.ExponentialTail) (ha : 0 < α) (ha' : α ≤ T.ζ/2) (hr : 2 ≤ R) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q ≤ d ∧ ∀ L g, HolderControl g 1 L →
      ∀ t : ℝ, 0 ≤ t → |r g t - ∫ p, g p ∂V.phaseMeasure| ≤ C*L*Real.exp (-q*t) := by
  let _ := V.finite_labels ht
  obtain ⟨K,c,J,hk,hc,hj,hu⟩ := V.unstable_representations ht ha ha'
  have h₁ : V.UnstableRegular (fun _ => 1) 1 α := by
    refine ⟨measurable_const,fun _ => by simp,Eventually.of_forall ?_⟩
    intro y x z I _ _ _
    constructor
    · simp only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,integral_zero]
      positivity
    intro b _
    simp only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero]
    positivity
  obtain ⟨U,hU⟩ := hu _ _ one_pos h₁
  let q := min d (c/2)
  have hq := lt_min h.rate (half_pos hc)
  have hp := h.constant
  have hR : 0 < R := by linarith
  refine ⟨((1+2*R)*(1+P)+P)*(K*1)*(1+2/c)*J,q,by positivity,hq,min_le_left _ _,
    fun L g hg t ht => ?_⟩
  rw [abs_sub_comm]
  refine (h.integrate V hU (by positivity) hr hc hq (min_le_left _ _)
    (min_le_right _ _) hg ht).trans_eq ?_
  unfold q
  ring

end Flows.Framework
