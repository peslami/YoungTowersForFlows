import Flows.Billiards3D.Tiles.TileSeamMass
import Flows.Billiards3D.Tiles.Coordinate

/-! # TileNearTile -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane}
variable {s t : ℝ} {i : Index × Index}

/-- A point of a product near a distinct
product in the same cube. The second product may be any
grid product, including a discarded one. -/
def nearTile (A : Block S) (U : Chart S K) (p : Coordinates) (e b : ℝ)
    (X : A.I → Plane) (Y : A.J → Plane) (i : Index × Index) (s : ℝ) :=
  A.point '' {z ∈ tile A U p e b X Y i | ∃ j, i ≠ j ∧ ∃ w ∈ tile A U p e b X Y j,
    dist (A.point z) (A.point w) ≤ s}

/-- The affine readings of both points use the same
two functions and the same domain in the section chart. -/
theorem nearTile_subset (f : Local K) (hk : 1 ≤ K) (hb : 0 < b)
    (hU : A.Q ⊆ U.domain) (ht : K^2*s+δ < t)
    (h : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ y ∈ Prod.snd '' A.patch U p e,
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ δ) :
    nearTile A U p e b X Y i s ⊆ seam U f b δ t i := by
  rintro _ ⟨z,⟨hz,j,hij,w,hw,hd⟩,rfl⟩
  have hh (a : A.I × A.J) : A.point a ∈ U.domain ∩ surface S :=
    ⟨hU (A.chart a).property, regular_subset S (A.point_regular a)⟩
  have ht' := (U.compare hk f (hh z) (hh w)).1.trans
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  exact ⟨hh z,near_face hb hij
    (show (X z.1,Y z.2) ∈ cell b i from ⟨hz.1.2,hz.2.2⟩)
    (show (X w.1,Y w.2) ∈ cell b j from ⟨hw.1.2,hw.2.2⟩)
    (h z.1 hz.1.1 z.2 hz.2.1) (h w.1 hw.1.1 w.2 hw.2.1) ht' ht⟩

end Flows.Billiards3D.Section.Tiles
