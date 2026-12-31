import Mathlib.MeasureTheory.Measure.Haar.Unique
import Flows.Billiards3D.Tiles.TileCylinder

/-! # TilePolar -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Frame
variable (F : Frame) {r : ℝ}

open MeasureTheory.Measure

/-- The volume normalization depends only on
the frame. The factor is positive and finite. -/
theorem factor : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    (volume : Measure E3) = c • F.axialVolume := by
  refine ⟨addHaarScalarFactor volume F.axialVolume,?_,ENNReal.coe_ne_top,
    isAddLeftInvariant_eq_smul _ _⟩
  simpa only [ne_eq,ENNReal.coe_eq_zero] using
    (addHaarScalarFactor_pos_of_isAddHaarMeasure volume F.axialVolume).ne'

/-- Integration over the cylinder in the frame
coordinates leaves ordinary plane volume on the disk. -/
theorem axial_integral (hr : 0 < r) {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in cyl F.v r, f (capPt F.v r x) ∂F.axialVolume =
      ∫⁻ u in ball (0:Plane) r, f (F.graph r u) := by
  let e := F.axialMap.toHomeomorph.toMeasurableEquiv
  have he : e ⁻¹' cyl F.v r = ball (0:Plane) r ×ˢ Ioo (0:ℝ) 1 := F.axial_preimage hr
  change ∫⁻ x in cyl F.v r, f (capPt F.v r x) ∂(Measure.map e
    ((volume : Measure Plane).prod (volume : Measure ℝ))) = _
  rw [MeasurableEquiv.restrict_map,he,← Measure.prod_restrict,lintegral_map_equiv]
  have hh (x : Plane × ℝ) : capPt F.v r (e x) = F.graph r x.1 := F.cap_axial r x
  simp_rw [hh]
  have h : Measurable (fun x : Plane × ℝ => f (F.graph r x.1)) :=
    (hf.comp (F.continuous_graph r).measurable).comp measurable_fst
  rw [lintegral_prod _ h.aemeasurable]
  simp [lintegral_const,Real.volume_Ioo]

end Flows.Billiards3D.Section.Frame
