module

public import Flows.Framework.Mixing.ScalarUnstable

/-! # Decay for complex densities regular along unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {Z : Set X} {C c γ D β α₀ α : ℝ}

/-- Complex unstable densities.
The real rate and exponent work simultaneously for all four products. -/
theorem unstable_rate_complex (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α₀)
    (ht : T.ExponentialTail) (ha : 0 < α) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      ∀ {f : M → ℂ} {K : ℝ}, V.ComplexUnstableRegular f K α →
      ∀ {g : M → ℂ} {L : ℝ}, HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t →
        ‖correlation ψ V.phaseMeasure f g t‖ ≤ P * K * L * Real.exp (-d*t) := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure V.phaseMeasure := ⟨V.phase_invariant.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨P,d,hP,hd,h⟩ := V.unstable_rate H hD ht ha
  refine ⟨4*P,d,by positivity,hd,?_⟩
  intro f K hf g L hg t htime
  have hi : Integrable f V.phaseMeasure :=
    Integrable.of_bound hf.measurable.aestronglyMeasurable K (.of_forall hf.bound)
  have hj := hg.integrable (μ := V.phaseMeasure) one_pos
  have hm := (hg.continuous one_pos).measurable.comp (ψ.time t)
  have hp : Integrable (fun p => ‖f p‖ * ‖g (ψ.act t p)‖) V.phaseMeasure := by
    refine (hi.norm.mul_const L).mono' (hf.measurable.norm.mul hm.norm).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg.bound _) (norm_nonneg _)
  obtain ⟨hr,hi'⟩ := bilinear_parts hf.measurable hm hp
  obtain ⟨h₁,h₂⟩ := hf.parts
  obtain ⟨h₃,h₄⟩ := hg.components
  have he (u v : M → ℝ) (hu : V.UnstableRegular u K α) (hv : HolderControl v 1 L) :
      |(∫ p, u p * v (ψ.act t p) ∂V.phaseMeasure) -
        (∫ p, u p ∂V.phaseMeasure) * (∫ p, v p ∂V.phaseMeasure)| ≤
        P * K * L * Real.exp (-d*t) := by
    rw [← Real.norm_eq_abs]
    exact h hu hv t htime
  unfold correlation
  refine (bilinear_bound (K := P*K*L*Real.exp (-d*t)) hr hi' ?_ ?_ ?_ ?_).trans_eq (by ring)
  · rw [(integral_parts hi).1,(integral_parts hj).1]
    exact he _ _ h₁ h₃
  · rw [(integral_parts hi).2,(integral_parts hj).2]
    exact he _ _ h₂ h₄
  · rw [(integral_parts hi).1,(integral_parts hj).2]
    exact he _ _ h₁ h₄
  · rw [(integral_parts hi).2,(integral_parts hj).1]
    exact he _ _ h₂ h₃

end
end Flows.Framework.YoungStructure.Realization
