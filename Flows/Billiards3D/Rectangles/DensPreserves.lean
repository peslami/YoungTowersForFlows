import Flows.Billiards3D.Rectangles.DensOrder

/-! # DensPreserves -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Exchanging the two futures preserves the product
of the four marginals. -/
theorem preserves (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasurePreserving exchange ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  refine ⟨exchange_measurable,Measure.ext fun s hs => ?_⟩
  let f := s.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have h : ∫⁻ p, f (exchange p) ∂(μ.prod ν).prod (μ.prod ν) =
      ∫⁻ p, f p ∂(μ.prod ν).prod (μ.prod ν) := by
    rw [order (fun p => f (exchange p)) (hf.comp exchange_measurable),lintegral_prod f hf.aemeasurable]
    have he (p : X × Y) : ∫⁻ q, f (p,q) ∂μ.prod ν =
        ∫⁻ x, ∫⁻ v, f (p,(x,v)) ∂ν ∂μ :=
      lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [lintegral_prod (fun p => ∫⁻ q, f (p,q) ∂μ.prod ν) hf.lintegral_prod_right'.aemeasurable]
    simp_rw [he]
    rfl
  rw [← lintegral_map hf exchange_measurable] at h
  simpa only [f,lintegral_indicator hs,setLIntegral_const,one_mul] using h

end Flows.Billiards3D.Section.Density
