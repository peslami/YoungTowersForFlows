import Flows.Billiards3D.Tiles.TileSeparateFamily
import Flows.Billiards3D.Tiles.TileUncovered

/-! # TileBoundary -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}

namespace Family
variable (P : Family A U F e b δ)
variable {s t c : ℝ}

/-- The union of the parts near a different
product in the same grid, at a specified section distance. -/
def boundary (s : ℝ) := ⋃ k : P.Key, nearTile A U (base e k.val.1) e b
  (P.X k.val.1) (P.Y k.val.1) k.val.2 s

/-- For distances below the tile side this set
includes every point near any other retained product. -/
theorem near_boundary (hs : s < b) {k k' : P.Key} (hn : k ≠ k')
    {x y : M} (hx : x ∈ P.piece k) (hy : y ∈ P.piece k') (hd : dist x y ≤ s) :
    x ∈ P.boundary s := by
  have he := P.same_cell hx hy (hd.trans_lt hs)
  refine mem_iUnion.mpr ⟨k,?_⟩
  rcases k with ⟨⟨a,i⟩,ha⟩
  rcases k' with ⟨⟨a',j⟩,hb⟩
  change a = a' at he
  subst a'
  have hij : i ≠ j := by
    intro h
    subst j
    exact hn rfl
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨z,⟨hz,j,hij,w,hw,hd⟩,rfl⟩

/-- Sum the near-face estimates using
the disjointness of the retained products in the section. -/
theorem boundary_mass [OpensMeasurableSpace M] [IsFiniteMeasure (flat S)]
    {l r : ℝ≥0∞} {G : Set M}
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hs : 2*t ≤ b) (ht' : K^2*s+δ < t)
    (hr : r ≠ ∞)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (hu : ∀ i ∈ F, cube (base e i) e ⊆ U.target ∧ onSection U (cube (base e i) e) ⊆ G)
    (hp : 0 < c) (hm : ∀ k, MeasurableSet (P.piece k))
    (hl : ∀ k, c*b^4 ≤ (flat S).real (P.piece k)) :
    (flat S).real (P.boundary s) ≤
      (64*r.toReal*K^4/c)*((δ+t)/b)*(flat S).real P.union := by
  have := P.finite hp hm hl
  let := Fintype.ofFinite P.Key
  rw [union,measureReal_iUnion_fintype P.disjoint hm,Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hh := hu k.val.1 k.val.1.property
  exact nearTile_fraction P.chart P.side_pos hδ P.error ht hs hr
    (P.affine k.val.1) k.property hv hh.1 hh.2 P.inside ht' (P.close k.val.1) hp (hl k)

end Family

end Flows.Billiards3D.Section.Tiles
