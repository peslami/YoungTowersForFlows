import Flows.Billiards3D.Tiles.TileFamily
import Flows.Billiards3D.Exchange.Exchange

/-! # TileSeparateFamily -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}

namespace Family
variable (P : Family A U F e b δ)

/-- Nearby points of different products are
in the same selected cube. -/
theorem same_cell {k k' : P.Key} {x y : M}
    (hx : x ∈ P.piece k) (hy : y ∈ P.piece k') (hd : dist x y < b) :
    k.val.1 = k'.val.1 := by
  by_contra hn
  have hn' : k.val.1.val ≠ k'.val.1.val := fun h => hn (Subtype.ext h)
  exact hd.not_ge (distinct_cells (zero_lt_one.trans_le P.chart) P.scale hn'
    (P.member k hx).2.1 (P.member k' hy).2.1 (P.member k hx).2.2 (P.cell_mem k' hy))

/-- All products are disjoint on the section. -/
theorem disjoint : Pairwise (fun i j : P.Key => Disjoint (P.piece i) (P.piece j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  have he := P.same_cell hi hj (by rw [dist_self]; exact P.side_pos)
  rcases i with ⟨⟨a,i⟩,ha⟩
  rcases j with ⟨⟨a',j⟩,hb⟩
  change a = a' at he
  subst a'
  have hn : i ≠ j := by
    intro he'
    subst j
    exact hij rfl
  obtain ⟨z,hz,rfl⟩ := hi
  obtain ⟨w,hw,hw'⟩ := hj
  have hwz := A.embedded.injective hw'
  subst w
  exact disjoint_left.mp (separate_tiles (A := A) (U := U) (p := base e a) (e := e)
    (X := P.X a) (Y := P.Y a) P.side_pos hn) hz hw

/-- Positive uniform mass gives finiteness of
the full family, with no truncation of the affine grid. -/
theorem finite [IsFiniteMeasure (flat S)] {c : ℝ} (hc : 0 < c)
    (hm : ∀ i, MeasurableSet (P.piece i))
    (hl : ∀ i, c*b^4 ≤ (flat S).real (P.piece i)) :
    Finite P.Key := by
  have hb := P.side_pos
  have hh := (flat S).finite_const_le_meas_of_disjoint_iUnion
    (ENNReal.ofReal_pos.mpr (show 0 < c*b^4 by positivity)) hm P.disjoint (measure_ne_top _ _)
  apply finite_univ_iff.mp
  exact hh.subset fun i _ => (ENNReal.ofReal_le_ofReal (hl i)).trans ENNReal.ofReal_toReal_le

end Family

end Flows.Billiards3D.Section.Tiles
