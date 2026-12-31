module

public import Flows.Framework.Decay.ProductObservation

/-! # Integrating the series bound at a fixed recovery depth -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.Recovery
noncomputable section
variable {C c p a r B : ℝ} {k i : ℕ}
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {W : ℕ → ℝ}

/-- Integral of the majorant.
The geometric bound is uniform in the past for fixed depth.
It gives integrability and justifies termwise integration. -/
theorem integral_series (hμ : μ univ = 1) (hC : 0 < C) {v : Y → ℝ}
    (hv : Integrable v μ) (hn : ∀ y, 0 ≤ v y)
    (hw : ∀ i, 0 ≤ W i) (hu : ∀ i, W i ≤ B) (p : ℝ) :
    Integrable (fun y => ∑' i, coefficient C p i (v y) * W i) μ ∧
    HasSum (fun i => (∫ y, coefficient C p i (v y) ∂μ) * W i)
      (∫ y, ∑' i, coefficient C p i (v y) * W i ∂μ) := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let F (i : ℕ) (y : Y) := coefficient C p i (v y) * W i
  let U (i : ℕ) := (2:ℝ)⁻¹ ^ i * (C * Real.exp (C*p)) * B
  have hi (i) : Integrable (F i) μ :=
    (coefficient_integrable hv hC p i).mul_const _
  have he (i y) : ‖F i y‖ ≤ U i := by
    obtain ⟨hl,ht⟩ := geometric hC (hn y) hw hu p i
    rw [Real.norm_eq_abs,abs_of_nonneg hl]
    exact ht
  have hs : Summable U :=
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).mul_right
      (C * Real.exp (C*p))).mul_right B
  have hf (y) : Summable fun i => F i y := summable hC (hn y) hw hu p
  constructor
  · apply (integrable_const (∑' i, U i)).mono'
    · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
        (f := fun s y => ∑ i ∈ s, F i y)
      · exact fun s => (integrable_finsetSum s (fun i _ => hi i)).aestronglyMeasurable
      exact Eventually.of_forall fun y => (hf y).hasSum
    exact Eventually.of_forall fun y => (norm_tsum_le_tsum_norm (hf y).norm).trans
      ((hf y).norm.tsum_le_tsum (fun i => he i y) hs)
  have ht : Summable fun i => ∫ y, ‖F i y‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ hs
    intro i
    have h := integral_mono (hi i).norm (integrable_const (U i)) (he i)
    simpa [integral_const,Measure.real,hμ] using h
  simpa only [F,integral_mul_const] using hasSum_integral_of_summable_integral_norm hi ht

end
end Flows.Framework.Recovery
