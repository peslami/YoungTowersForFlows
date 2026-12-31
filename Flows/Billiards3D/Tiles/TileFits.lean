import Flows.Billiards3D.Tiles.TileInset
import Flows.Billiards3D.Tiles.TileRegion

/-! # TileFits -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {e b : ℝ}
variable {p x y : Coordinates} {s t : ℝ}
variable {K δ : ℝ} {i : Index × Index}

/-- Keep an affine grid product when the preimage
of its double fits in the cube with a margin of K times the side.
The inverse metric comparison then gives at least one side
of separation in affine coordinates. -/
def fits (f : Local K) (p : Coordinates) (e b : ℝ) (i : Index × Index) :=
  f.coord ⁻¹' (wide (corner b i.1) b ×ˢ wide (corner b i.2) b) ⊆ inset p e (K*b)

/-- The distance between any two points in the
doubled product is at most four times the side. -/
theorem doubled_bound (hb : 0 < b) (u v : Plane)
    (hx : x ∈ wide u b ×ˢ wide v b) (hy : y ∈ wide u b ×ˢ wide v b) :
    dist x y ≤ 4*b := by
  let z : Coordinates := (WithLp.toLp 2 (fun j => u j-b/2),WithLp.toLp 2 (fun j => v j-b/2))
  have hc : wide u b ×ˢ wide v b ⊆ cube z (2*b) := by
    intro q h j
    change q.1 j ∈ Icc (u j-b/2) (u j-b/2+2*b) ∧
      q.2 j ∈ Icc (v j-b/2) (v j-b/2+2*b)
    exact ⟨⟨(h.1 j).1.le,by linarith only [(h.1 j).2]⟩,
      ⟨(h.2 j).1.le,by linarith only [(h.2 j).2]⟩⟩
  exact (Block.cube_bound (by positivity) (hc hx) (hc hy)).trans_eq (by ring)

/-- Farther than five chart bounds times the side
from the faces, the entire doubled product fits. -/
theorem fits_of_inside (f : Local K) (hk : 0 < K) (hb : 0 < b)
    (hx : x ∈ inset p e (5*K*b))
    (hi : f.coord x ∈ wide (corner b i.1) b ×ˢ wide (corner b i.2) b) :
    fits f p e b i := by
  intro y hy
  have hl : dist x y ≤ K * dist (f.coord x) (f.coord y) := by
    rw [dist_eq_norm,dist_eq_norm,Local.coord,Local.coord,← map_sub,sub_sub_sub_cancel_right]
    exact f.lower _
  apply inset_transfer hx
  exact hl.trans ((mul_le_mul_of_nonneg_left (doubled_bound hb _ _ hi hy) hk.le).trans_eq
    (by ring))

end Flows.Billiards3D.Section.Tiles
