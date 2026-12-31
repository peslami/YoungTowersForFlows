import Flows.Billiards3D.Exchange.Product

/-! # DensOrder -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Integrate over the two pasts and futures against
the product of the four marginal measures. Move the second
future to the outside and fix it before the first past. -/
theorem order (f : (X × Y) × (X × Y) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(μ.prod ν).prod (μ.prod ν) =
      ∫⁻ u, ∫⁻ y, ∫⁻ x, ∫⁻ v, f ((x,y),(u,v)) ∂ν ∂μ ∂ν ∂μ := by
  let g := fun p : (X × Y) × X => ∫⁻ v, f (p.1,(p.2,v)) ∂ν
  have hg : Measurable g := by
    apply Measurable.lintegral_prod_right'
      (f := fun q : ((X × Y) × X) × Y => f (q.1.1,(q.1.2,q.2)))
    exact hf.comp (by fun_prop)
  rw [lintegral_prod f hf.aemeasurable]
  have he (p : X × Y) : ∫⁻ q, f (p,q) ∂μ.prod ν = ∫⁻ u, g (p,u) ∂μ :=
    lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun p u => g (p,u)) hg.aemeasurable]
  exact lintegral_congr fun u =>
    lintegral_prod_symm _ (hg.comp (measurable_id.prodMk measurable_const)).aemeasurable

end Flows.Billiards3D.Section.Density
