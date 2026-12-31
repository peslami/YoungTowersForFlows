import Flows.Billiards3D.Tiles.TileSquare

/-! # TilePlaneVolume -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {κ a β r : ℝ}

/-- The area of a product of coordinate intervals
is their product of lengths in the orthonormal plane. -/
theorem area_product (s : Fin 2 → Set ℝ) (h : ∀ i, MeasurableSet (s i)) :
    volume {x : Plane | ∀ i, x i ∈ s i} = volume (s 0) * volume (s 1) := by
  let D := Set.pi univ s
  have hm : MeasurableSet D := MeasurableSet.univ_pi h
  have he : {x : Plane | ∀ i, x i ∈ s i} = WithLp.ofLp ⁻¹' D := by
    ext x
    simp [D,Set.mem_pi]
  rw [he,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]

/-- Exact areas for the three squares. -/
theorem square_areas (p : Plane) (b : ℝ) :
    volume (core p b) = ENNReal.ofReal (b/2) ^ 2 ∧
    volume (square p b) = ENNReal.ofReal b ^ 2 ∧
    volume (wide p b) = ENNReal.ofReal (2*b) ^ 2 := by
  unfold core square wide
  rw [area_product _ (fun _ => measurableSet_Ioo),area_product _ (fun _ => measurableSet_Ico),
    area_product _ (fun _ => measurableSet_Ioo)]
  simp only [Real.volume_Ioo, Real.volume_Ico, sq,add_sub_cancel_left]
  constructor
  · congr 2 <;> ring
  exact ⟨trivial,by congr 2 <;> ring⟩

end Flows.Billiards3D.Section.Tiles
