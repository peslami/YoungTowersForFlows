import Flows.Billiards3D.Tiles.TileCoverInside

/-! # TileGridMargin -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane}

/-- Every retained box has the prescribed margin
in its original cube. -/
theorem tile_inset (f : Local K) (hd : δ ≤ b/4)
    (h : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ y ∈ Prod.snd '' A.patch U p e,
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ δ)
    {i : Index × Index} (hi : fits f p e b i)
    {z : A.I × A.J} (hz : z ∈ tile A U p e b X Y i) :
    U.coord (A.point z) ∈ inset p e (K*b) := by
  have ht := h z.1 hz.1.1 z.2 hz.2.1
  rw [Prod.dist_eq,max_le_iff] at ht
  exact hi ⟨outer_square hz.1.2 (ht.1.trans hd),outer_square hz.2.2 (ht.2.trans hd)⟩

/-- Positive margins remove the ambiguity of the
grid faces even when the original cubes are closed. -/
theorem inset_cell {s : ℝ} (hs : 0 < s) (i : Index × Index) :
    inset (base e i) e s ⊆ cell e i := by
  intro x hx
  have hh := mem_inset.mp hx
  constructor
  · intro j
    have hu := (hh j).1
    change x.1 j ∈ Ico ((base e i).1 j) ((base e i).1 j + e)
    exact ⟨by linarith only [hs,hu.1],by linarith only [hs,hu.2]⟩
  intro j
  have hv := (hh j).2
  change x.2 j ∈ Ico ((base e i).2 j) ((base e i).2 j + e)
  exact ⟨by linarith only [hs,hv.1],by linarith only [hs,hv.2]⟩

/-- A point of one retained product is at least
one tile side from every point in a distinct section cell. -/
theorem distinct_cells (hk : 0 < K) (he : 0 < e)
    {i j : Index × Index} (hij : i ≠ j) {x y : M}
    (hx : x ∈ U.domain ∩ surface S) (hy : y ∈ U.domain ∩ surface S)
    (h : U.coord x ∈ inset (base e i) e (K*b)) (h' : U.coord y ∈ cell e j) :
    b ≤ dist x y := by
  by_contra! hd
  have hp := mul_lt_mul_of_pos_left hd hk
  have hu := (U.bound x hx y hy).1.trans_lt hp
  have hh := inset_transfer (t := K*b-dist (U.coord x) (U.coord y)) h
    (by rw [sub_sub_cancel])
  exact disjoint_left.mp ((cell_partition he).2 hij) (inset_cell (sub_pos.mpr hu) i hh) h'

end Flows.Billiards3D.Section.Tiles
