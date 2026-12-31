import Flows.Billiards3D.Tiles.TileGrid

/-! # TileCellVolume -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {e b : ℝ}

/-- The closed coordinate cube has the fourth
power of its side as volume. -/
theorem cube_volume (p : Coordinates) (e : ℝ) :
    volume (cube p e) = ENNReal.ofReal e ^ 4 := by
  let V := fun u : Plane => {x : Plane | ∀ i, x i ∈ Icc (u i) (u i+e)}
  have hc : cube p e = V p.1 ×ˢ V p.2 := by
    ext x
    simp only [cube,mem_ofPred_eq,mem_prod,V,forall_and]
  have hm (u : Plane) : volume (V u) = ENNReal.ofReal e ^ 2 := by
    unfold V
    rw [area_product _ (fun _ => measurableSet_Icc)]
    simp only [Real.volume_Icc,add_sub_cancel_left,sq]
  rw [hc,Measure.volume_eq_prod,Measure.prod_prod,hm,hm,← pow_add]

/-- The grid cell is Borel and has full volume
inside its closed cube. -/
theorem cell_volume (i : Index × Index) (e : ℝ) :
    MeasurableSet (cell e i) ∧ volume (cell e i) = ENNReal.ofReal e ^ 4 ∧
      volume (cube (base e i) e \ cell e i) = 0 := by
  have hm : MeasurableSet (cell e i) :=
    (square_measurable _ _).prod (square_measurable _ _)
  have hv : volume (cell e i) = ENNReal.ofReal e ^ 4 := by
    rw [cell,Measure.volume_eq_prod,Measure.prod_prod,(square_areas _ _).2.1,
      (square_areas _ _).2.1,← pow_add]
  refine ⟨hm,hv,?_⟩
  rw [measure_sdiff (cell_subset e i) hm.nullMeasurableSet (by rw [hv]; finiteness),
    hv,cube_volume,tsub_self]

end Flows.Billiards3D.Section.Tiles
