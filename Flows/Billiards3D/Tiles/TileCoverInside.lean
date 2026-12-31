import Flows.Billiards3D.Tiles.TileFits

/-! # TileCoverInside -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane}

/-- The products in the selected cube use
the affine grid and the actual two projections of the patch. -/
def tile (A : Block S) (U : Chart S K) (p : Coordinates) (e b : ℝ)
    (X : A.I → Plane) (Y : A.J → Plane) (i : Index × Index) :=
  box (Prod.fst '' A.patch U p e) (Prod.snd '' A.patch U p e)
    X Y (corner b i.1) (corner b i.2) b b

/-- The retained products cover every point of
the block outside the stated boundary strip in this cube. -/
theorem covered (f : Local K) (hk : 0 < K) (hb : 0 < b) (hd : δ ≤ b/4)
    (h : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ y ∈ Prod.snd '' A.patch U p e,
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ δ)
    {z : A.I × A.J} (hz : U.coord (A.point z) ∈ inset p e (5*K*b)) :
    ∃ i, fits f p e b i ∧ z ∈ tile A U p e b X Y i := by
  have hp : z ∈ A.patch U p e := inset_subset (by positivity) hz
  have hx : z.1 ∈ Prod.fst '' A.patch U p e := mem_image_of_mem _ hp
  have hy : z.2 ∈ Prod.snd '' A.patch U p e := mem_image_of_mem _ hp
  let i := (locate b (X z.1),locate b (Y z.2))
  have hi : (X z.1,Y z.2) ∈ cell b i := (cell_iff hb _ _).mpr rfl
  refine ⟨i,fits_of_inside f hk hb hz ?_,⟨hx,hi.1⟩,⟨hy,hi.2⟩⟩
  have ht := h z.1 hx z.2 hy
  rw [Prod.dist_eq,max_le_iff] at ht
  exact ⟨outer_square hi.1 (ht.1.trans hd),outer_square hi.2 (ht.2.trans hd)⟩

/-- Two distinct products in one grid are disjoint. -/
theorem separate_tiles (hb : 0 < b) :
    Pairwise (fun i j => Disjoint (tile A U p e b X Y i) (tile A U p e b X Y j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hz hw
  exact disjoint_left.mp ((cell_partition hb).2 hij)
    (show (X z.1,Y z.2) ∈ cell b i from ⟨hz.1.2,hz.2.2⟩) ⟨hw.1.2,hw.2.2⟩

end Flows.Billiards3D.Section.Tiles
