import Flows.Billiards3D.Tiles.TileFamily

/-! # TileUncovered -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}

namespace Family
variable (P : Family A U F e b δ)

/-- The uncovered part of the block is contained
in the part outside the selected cells together with their
boundary strips. -/
theorem uncovered :
    A.Q \ P.union ⊆ (A.Q \ ⋃ j : F, onSection U (cell e j)) ∪
      ⋃ j : F, onSection U (cube (base e j) e \ inset (base e j) e (5*K*b)) := by
  intro x hx
  by_cases hs : x ∈ ⋃ j : F, onSection U (cell e j)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hs
    right
    refine mem_iUnion.mpr ⟨j,hj.1,cell_subset e j hj.2,?_⟩
    intro hi
    let z := A.chart.symm ⟨x,hx.1⟩
    have hz : A.point z = x := congrArg Subtype.val (A.chart.apply_symm_apply _)
    have ht : U.coord (A.point z) ∈ inset (base e j) e (5*K*b) := by rwa [hz]
    obtain ⟨i,hi',hm⟩ := covered (P.affine j) (zero_lt_one.trans_le P.chart)
      P.side_pos P.error (P.close j) ht
    exact hx.2 (mem_iUnion.mpr ⟨⟨(j,i),hi'⟩,z,hm,hz⟩)
  exact .inl ⟨hx.1,hs⟩

/-- Bound the loss of the affine subdivision
in terms of the original flat measure of the selected cells. -/
theorem loss [OpensMeasurableSpace M] [IsFiniteMeasure (flat S)]
    {l r : ℝ≥0∞} {G : Set M} (hs : 2*(5*K*b) ≤ e)
    (hl : 0 < l) (hl' : l ≠ ∞) (hr : r ≠ ∞)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (ht : ∀ i ∈ F, cube (base e i) e ⊆ U.target ∧ onSection U (cube (base e i) e) ⊆ G) :
    let B := ⋃ j : F, onSection U (cell e j)
    (flat S).real (A.Q \ P.union) ≤ (flat S).real (A.Q \ B) +
      (8*r.toReal/l.toReal)*((5*K*b)/e)*(flat S).real B := by
  have hk := zero_lt_one.trans_le P.chart
  have hb := P.side_pos
  have h := rim_sum hk (by positivity) hs P.scale hl hl' hr hv ht
  exact (measureReal_mono P.uncovered).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl h))

end Family

end Flows.Billiards3D.Section.Tiles
