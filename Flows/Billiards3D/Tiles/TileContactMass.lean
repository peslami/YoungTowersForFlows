import Flows.Billiards3D.Tiles.TileContactSet

/-! # TileContactMass -/

open Billiard3D Billiard3D.Table Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {s : Set (Phase T)} {x : E3 × E3}

/-- The projection of one lifted obstacle accounts
for the entire measure in the section window. -/
theorem contact_mass (hF : W.F = frames z) (hu : s ⊆ W.source (periodic hT))
    (hs : MeasurableSet s) :
    flat (periodic hT) s = (T.cellMeasure univ)⁻¹ *
      outMeasure W.F.o W.F.r (W.contactSet hT s) := by
  have hm := W.contact_meas hT hs
  have h := Curvature.lifted_cell (z.ball 0) hm (W.contact_wall hT hF)
    (measurable_const (a := (1:ℝ≥0∞)))
  rw [setLIntegral_const,one_mul] at h
  have he : T.outO (z.ball 0) = outMeasure W.F.o W.F.r := by rw [hF]; rfl
  rw [he] at h
  rw [← h,flat,Measure.map_apply (periodic hT).borel hs,
    Table.muFlat_eq (offset_separation hT) (offset_lt hT),
    Measure.map_apply (continuous_flow0 _).measurable ((periodic hT).borel hs)]
  rw [← MeasureTheory.lintegral_indicator_one
    ((continuous_flow0 _).measurable ((periodic hT).borel hs))]
  apply lintegral_congr_ae
  apply Measure.ae_smul_measure
  rw [cellMeasure,Measure.ae_sum_iff]
  intro i
  filter_upwards [ae_outO (i,0)] with x hx
  change (readPoint hT ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) x = _
  by_cases ht : readPoint hT x ∈ s
  · rw [indicator_of_mem (show x ∈ readPoint hT ⁻¹' s from ht),
      indicator_of_mem (W.cell_member hT hF hu hx.1 hx.2 ht)]
  have hn : tshift (z.ball 0).2 x ∉ W.contactSet hT s := by
    intro h'
    exact ht (by simpa only [mem_preimage,read_shift] using h'.2)
  rw [indicator_of_notMem (show x ∉ readPoint hT ⁻¹' s from ht),indicator_of_notMem hn]

end Flows.Billiards3D.Section.Window.Data
