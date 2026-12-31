import Flows.Billiards3D.Tiles.TileRimFraction

/-! # TileRimSum -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}
variable {F : Set (Index × Index)}
variable {s : ℝ}


/-- Sum the boundary charges over all selected
cells. Strips of closed cubes may overlap on the faces. -/
theorem rim_sum [IsFiniteMeasure (flat S)]
    (hk : 0 < K) (hs : 0 ≤ s) (he : 2*s ≤ e) (hp : 0 < e)
    (hl : 0 < l) (hl' : l ≠ ∞) (hr : r ≠ ∞)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (ht : ∀ i ∈ F, cube (base e i) e ⊆ U.target ∧ onSection U (cube (base e i) e) ⊆ G) :
    (flat S).real (⋃ i : F, onSection U (cube (base e i) e \ inset (base e i) e s)) ≤
      (8*r.toReal/l.toReal)*(s/e)*(flat S).real (⋃ i : F, onSection U (cell e i)) := by
  let := (finite_cells hk hp hl hv ht).fintype
  have hm (i : F) := (flat_cell hk i.val hv (ht i i.property).1 (ht i i.property).2).1
  rw [measureReal_iUnion_fintype (f := fun i : F => onSection U (cell e i))
    (disjoint_cells U hp F) hm,Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact rim_fraction hk hs he hp hl hl' hr i.val hv (ht i i.property).1 (ht i i.property).2

end Flows.Billiards3D.Section.Tiles
