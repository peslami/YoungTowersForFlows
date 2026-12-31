module

public import Flows.Framework.Recovery.MeanRecovery

/-! # Integration of uniformly weighted height families -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}
    {d : Z → ℝ} {a K : ℝ}

/-- Uniform integrability over a normalized base.
The displacement may depend on the base point. Its size does
not affect the integral of the absolute value in height. -/
theorem WeightedHeight.family (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}, μ univ = 1 →
      ∀ (F : Z → ℝ → ℝ) (d : Z → ℝ) (K : ℝ), Measurable (uncurry F) →
      (∀ᵐ z ∂μ, WeightedHeight (F z) a (d z) K) →
      Integrable (uncurry F) (μ.prod volume) ∧
      (∫ z, |uncurry F z| ∂μ.prod volume) ≤ C*K := by
  obtain ⟨C,hc,he⟩ := integral ha
  refine ⟨C,hc,?_⟩
  intro Z _ μ hμ F d K hm hw
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hi : ∀ᵐ z ∂μ, Integrable (F z) ∧ (∫ s, |F z s|) ≤ C*K := by
    filter_upwards [hw] with z hz
    exact he _ _ _ (hm.comp (measurable_const.prodMk measurable_id)) hz
  have hj : Integrable (uncurry F) (μ.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hi.mono fun _ h => h.1,?_⟩
    apply (integrable_const (C*K)).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hi] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [uncurry,Real.norm_eq_abs] using hz.2
  refine ⟨hj,?_⟩
  rw [integral_prod _ hj.abs]
  refine (integral_mono_ae hj.abs.integral_prod_left (integrable_const (C*K))
    (hi.mono fun _ h => h.2)).trans_eq ?_
  simp [integral_const,Measure.real,hμ]

end
end Flows.Framework
