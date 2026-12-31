module

public import Flows.Anosov.Passages.TransverseRectangles

/-! # Extension of the density formula -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ}

/-- Equality of the restrictions.
Use uniqueness of finite measures agreeing on the generating rectangles. -/
theorem Density.restrict [IsFiniteMeasure m] (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) :
    m.restrict (I ×ˢ J) =
      ((ν.prod σ).withDensity (fun z => ENNReal.ofReal (H z))).restrict (I ×ˢ J) := by
  apply Measure.ext_prod
  intro D R hd hr
  rw [Measure.restrict_apply (hd.prod hr),Measure.restrict_apply (hd.prod hr),prod_inter_prod,
    withDensity_apply _ ((hd.inter hi).prod (hr.inter hj)),← ofReal_measureReal,
    h.measure _ inter_subset_right _ inter_subset_right (hd.inter hi) (hr.inter hj)]
  have hs : (D ∩ I) ×ˢ (R ∩ J) ⊆ I ×ˢ J := prod_mono inter_subset_right inter_subset_right
  apply ofReal_integral_eq_lintegral_ofReal (h.integrable.mono_set hs)
  filter_upwards [ae_restrict_mem ((hd.inter hi).prod (hr.inter hj))] with z hz
  exact h.lower.le.trans (h.bounds _ (hs hz)).1

/-- Density on Borel subsets.
Use the nonnegative integral of the density in the whole rectangle. -/
theorem Density.borel [IsFiniteMeasure m] (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (hb : S ⊆ I ×ˢ J) :
    m S = (∫⁻ z in S, ENNReal.ofReal (H z) ∂ν.prod σ) ∧
    m.real S = ∫ z in S, H z ∂ν.prod σ := by
  have he := congrArg (fun μ : Measure (ℝ × ℝ) => μ S) (h.restrict hi hj)
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,inter_eq_self_of_subset_left hb,
    withDensity_apply _ hs] at he
  refine ⟨he,?_⟩
  have hp : 0 ≤ᵐ[(ν.prod σ).restrict S] H := by
    filter_upwards [ae_restrict_mem hs] with z hz
    exact h.lower.le.trans (h.bounds _ (hb hz)).1
  rw [measureReal_def,he,← ofReal_integral_eq_lintegral_ofReal (h.integrable.mono_set hb) hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]

end Flows.Anosov.Transverse
