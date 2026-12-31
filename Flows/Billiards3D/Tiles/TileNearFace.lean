import Flows.Billiards3D.Tiles.TileAffineStrip

/-! # TileNearFace -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {e b : ℝ}
variable {p x y : Coordinates} {s t : ℝ}
variable {δ K : ℝ} {i j : Index × Index}

/-- Moving from a grid product to another forces
the first point near a face. Each point is read with the
prescribed coordinate error. -/
theorem near_face (hb : 0 < b) (hij : i ≠ j)
    {u v : Coordinates} (hu : u ∈ cell b i) (hv : v ∈ cell b j)
    (hx : dist x u ≤ δ) (hy : dist y v ≤ δ) (hd : dist x y ≤ s)
    (ht : s+δ < t) :
    x ∈ inset (base b i) b (-δ) \ inset (base b i) b t := by
  have hu' : u ∈ inset (base b i) b 0 := by
    simpa only [mem_inset,add_zero,sub_zero] using
      (show ∀ k, u.1 k ∈ Icc ((base b i).1 k) ((base b i).1 k + b) ∧
        u.2 k ∈ Icc ((base b i).2 k) ((base b i).2 k + b) from cell_subset b i hu)
  refine ⟨inset_transfer hu' (by rw [zero_sub,neg_neg,dist_comm]; exact hx),?_⟩
  intro hh
  have hv' : v ∈ inset (base b i) b (t-(s+δ)) :=
    inset_transfer hh (by rw [sub_sub_cancel]; exact (dist_triangle x y v).trans (add_le_add hd hy))
  exact disjoint_left.mp ((cell_partition hb).2 hij) (inset_cell (sub_pos.mpr ht) i hv') hv

end Flows.Billiards3D.Section.Tiles
