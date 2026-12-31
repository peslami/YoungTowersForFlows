module

public import ErgodicTheory.Inducing.InducedMeasure
public import Flows.Framework.ReturnMaps.OriginIntegrals

/-! # The normalized restriction in rectangle coordinates

Use the Borel chart to transfer Kac's formula and induced invariance
to the product coordinates of the rectangle.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.ReturnChart
open Inducing Tower
variable {X Y M ι S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    [MeasurableSpace S] {ψ : BorelFlow M} {P : SectionMap ψ S}
    (D : ReturnChart P X Y ι) {μ : Measure S}

/-- Return index in section coordinates.
Only values on the chart image enter the induced transformation. -/
def steps (x : S) : ℕ := D.n (D.coords x).1

/-- Normalized rectangle measure. Transfer the
restriction to the chart and divide by the measure of the rectangle. -/
noncomputable def normalized (μ : Measure S) : Measure (X × Y) :=
  (μ (range D.point))⁻¹ • (μ.restrict (range D.point)).map D.coords

/-- Chart inverse on the rectangle. The chosen
extension of the inverse chart does not enter the integral. -/
theorem point_coords {x : S} (hx : x ∈ range D.point) : D.point (D.coords x) = x := by
  obtain ⟨p,rfl⟩ := hx
  rw [D.left p]

/-- Chart transfer. Reading back the section point
from the product coordinates restores the restricted measure. -/
theorem chart_measure (hr : MeasurableSet (range D.point)) :
    MeasurePreserving D.point ((μ.restrict (range D.point)).map D.coords)
      (μ.restrict (range D.point)) := by
  refine ⟨D.chart,?_⟩
  have he : D.point ∘ D.coords =ᵐ[μ.restrict (range D.point)] id :=
    (ae_restrict_mem hr).mono fun _ hx => D.point_coords hx
  rw [Measure.map_map D.chart D.inverse,Measure.map_congr he,Measure.map_id]

variable [IsFiniteMeasure μ]

/-- Unit mass. Positive finite rectangle mass
justifies normalization. -/
theorem normalized_mass (hp : μ (range D.point) ≠ 0) : D.normalized μ univ = 1 := by
  rw [normalized,smul_apply,smul_eq_mul,Measure.map_apply D.inverse MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

/-- Return invariance in the chart. The induced map
and the chart return agree under the coordinate change. -/
theorem normalized_invariant (h : FirstReturn P.f (range D.point) D.steps μ) :
    MeasurePreserving D.rectangle.R (D.normalized μ) (D.normalized μ) := by
  apply MeasurePreserving.smul_measure
  refine ⟨D.rectangle.map_measurable,?_⟩
  have he : D.rectangle.R ∘ D.coords =ᵐ[μ.restrict (range D.point)]
      D.coords ∘ induced P.f D.steps := by
    filter_upwards [ae_restrict_mem h.rectangle] with x hx
    change D.coords (P.f^[D.steps x] (D.point (D.coords x))) = _
    rw [D.point_coords hx]
    rfl
  rw [Measure.map_map D.rectangle.map_measurable D.inverse,Measure.map_congr he,
    ← Measure.map_map D.inverse h.measurable,h.invariant.map_eq]

/-- Integrability of the chart time. Apply the
absolute integral estimate to the original roof. -/
theorem integrable_time (hp : μ (range D.point) ≠ 0)
    (h : FirstReturn P.f (range D.point) D.steps μ) (ht : Integrable P.τ μ) :
    Integrable D.rectangle.t (D.normalized μ) := by
  have hi := (D.chart_measure h.rectangle).integrable_comp_of_integrable
    (h.integrable P.roof_measurable ht)
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr hp)
  refine hi.congr (Eventually.of_forall fun p => ?_)
  change elapsed P.f P.τ (D.n (D.coords (D.point p)).1) (D.point p) = _
  rw [D.left p]
  rfl

/-- Normalized Kac formula in coordinates. Each
integral over the original section acquires the same factor. -/
theorem normalized_kac (h : FirstReturn P.f (range D.point) D.steps μ)
    {g : S → ℝ} (hg : Measurable g) (hi : Integrable g μ) :
    (∫ p, elapsed P.f g (D.n p.1) (D.point p) ∂D.normalized μ) =
      ((μ (range D.point))⁻¹).toReal * ∫ x, g x ∂μ := by
  have hm : Measurable fun p : ℕ × S => elapsed P.f g p.1 p.2 :=
    measurable_from_prod_countable_right (measurable_elapsed P.map_measurable hg)
  have hb : Measurable fun p : X × Y => elapsed P.f g (D.n p.1) (D.point p) :=
    hm.comp ((D.index.comp measurable_fst).prodMk D.chart)
  rw [normalized,integral_smul_measure,smul_eq_mul,
    integral_map D.inverse.aemeasurable hb.aestronglyMeasurable,← h.kac hg hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem h.rectangle] with x hx
  rw [D.point_coords hx]
  rfl

end Flows.Framework.ReturnChart
