import Flows.Billiards3D.FluxCharts.ChartFluxArea

/-! # Comparison for arbitrary measurable subsets of the four-dimensional chart -/
open Billiard3D Real MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable (F G : Frame) {c : E3} {r : ℝ} {y : Plane}

def disk := closedBall (0 : Plane) 1

def flat (F : Frame) := (volume.restrict disk).map (cap F)

def round (F : Frame) := area.restrict (cap F '' disk)

instance : IsFiniteMeasure (round F) := by unfold round; infer_instance
instance : IsFiniteMeasure (flat F) := by
  have : IsFiniteMeasure (volume.restrict disk) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  unfold flat
  infer_instance

theorem disk_bounds :
    ENNReal.ofReal (3/64) • flat F ≤ round F ∧ round F ≤ (3:ℝ≥0∞) • flat F := by
  have h (S : Set E3) (hs : MeasurableSet S) :
      ENNReal.ofReal (3/64) * flat F S ≤ round F S ∧ round F S ≤ 3 * flat F S := by
    have ha := (hs.preimage (cap_meas F)).inter (show MeasurableSet disk from measurableSet_closedBall)
    rw [flat,round,Measure.map_apply (cap_meas F) hs,Measure.restrict_apply hs,
      Measure.restrict_apply (hs.preimage (cap_meas F)),← image_preimage_inter]
    exact ⟨cap_lower F ha (fun y hy => mem_closedBall_zero_iff.mp hy.2),cap_upper F ha⟩
  exact ⟨Measure.le_iff.mpr (fun S hs => (h S hs).1),Measure.le_iff.mpr (fun S hs => (h S hs).2)⟩

variable {S : Set (Plane × Plane)}

theorem areas (hs : MeasurableSet S) (hS : S ⊆ disk ×ˢ disk) :
    let U := Prod.map (cap F) (cap G) '' S
    ENNReal.ofReal (3/64) * (ENNReal.ofReal (3/64) * volume S) ≤ (area.prod area) U ∧
      (area.prod area) U ≤ 3 * (3 * volume S) := by
  let f := Prod.map (cap F) (cap G)
  have hi : MeasurableEmbedding f := (cap_emb F).prodMap (cap_emb G)
  have hm := hi.measurableSet_image' hs
  have hr : (round F).prod (round G) (f '' S) = (area.prod area) (f '' S) := by
    rw [round,round,Measure.prod_restrict,Measure.restrict_apply hm,inter_eq_self_of_subset_left]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨_,(hS hz).1,rfl⟩,⟨_,(hS hz).2,rfl⟩⟩
  have hl : (flat F).prod (flat G) (f '' S) = volume S := by
    rw [flat,flat,Measure.map_prod_map _ _ (cap_meas F) (cap_meas G),Measure.prod_restrict,
      Measure.map_apply hi.measurable hm,preimage_image_eq _ hi.injective,
      Measure.restrict_apply hs,inter_eq_self_of_subset_left hS]
    rfl
  have hf := disk_bounds F
  have hg := disk_bounds G
  have ha := Measure.prod_mono hf.1 hg.1
  have hb := Measure.prod_mono hf.2 hg.2
  rw [Measure.prod_smul_left,Measure.prod_smul_right] at ha hb
  have ha' := ha (f '' S)
  have hb' := hb (f '' S)
  rw [smul_apply,smul_apply,hl,hr] at ha' hb'
  exact ⟨ha',hb'⟩

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
