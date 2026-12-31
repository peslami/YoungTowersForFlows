import Flows.Billiards3D.Tiles.TileFlatCell

/-! # TileFiniteCells -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}
variable {F : Set (Index × Index)}

omit [OpensMeasurableSpace M] in
/-- The pulled back cells remain disjoint after
restriction to any family of indices. -/
theorem disjoint_cells (U : Chart S K) (he : 0 < e) (F : Set (Index × Index)) :
    Pairwise (fun i j : F => Disjoint (onSection U (cell e i)) (onSection U (cell e j))) := by
  intro i j hij
  have h := (cell_partition he).2 (show i.val ≠ j.val from fun h => hij (Subtype.ext h))
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp h hx.2 hy.2

/-- The lower comparison gives finiteness without
a separate bound on the diameter of the chart target. -/
theorem finite_cells [IsFiniteMeasure (flat S)] (hk : 0 < K) (he : 0 < e) (hl : 0 < l)
    (hv : ∀ s ⊆ G, MeasurableSet s →
      let V := volume (U.coord '' (s ∩ surface S))
      flat S s ∈ Icc (l*V) (r*V))
    (ht : ∀ i ∈ F, cube (base e i) e ⊆ U.target ∧ onSection U (cube (base e i) e) ⊆ G) :
    F.Finite := by
  have h (i : F) := flat_cell hk i.val hv (ht i i.property).1 (ht i i.property).2
  have h₀ : 0 < l*ENNReal.ofReal e ^ 4 := by positivity
  have hh := (flat S).finite_const_le_meas_of_disjoint_iUnion h₀
    (As := fun i : F => onSection U (cell e i)) (fun i => (h i).1)
    (disjoint_cells U he F) (measure_ne_top _ _)
  have hu : (univ : Set F).Finite := hh.subset (fun i _ => (h i).2.1.1)
  exact finite_coe_iff.mp (finite_univ_iff.mp hu)

end Flows.Billiards3D.Section.Tiles
