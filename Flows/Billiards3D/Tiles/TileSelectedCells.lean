import Flows.Billiards3D.Tiles.TileFixedSelection

/-! # TileSelectedCells -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}
variable {F : Set (Index × Index)}
variable {a β t D ε : ℝ}
variable {κ : ℝ} {H : A.I × A.J → ℝ}

/-- Keep a finite family of cells meeting
the block off the exceptional set. The complement in the
block is charged to that set and to the discarded cells. -/
theorem selected_cells [IsFiniteMeasure (flat S)]
    (hk : 0 < K) (ht : 0 < t) (hl : 0 < l) (hu : r ≠ ∞) (hε : 0 < ε)
    (hv : ∀ s ⊆ G, MeasurableSet s →
      let V := volume (U.coord '' (s ∩ surface S))
      flat S s ∈ Icc (l*V) (r*V))
    (hE : MeasurableSet E) (hm : (flat S).real E ≤ D * t^(a/4))
    (hU : A.Q ⊆ U.domain)
    (hx : ∀ p, (∃ x ∈ A.Q, U.coord x ∈ cube p (side β t)) →
      cube p (side β t) ⊆ U.target ∧ onSection U (cube p (side β t)) ⊆ G) :
    let e := side β t
    ∃ F : Set (Index × Index), F.Finite ∧
      (∀ i ∈ F, (∃ x ∈ A.Q \ E, U.coord x ∈ cell e i) ∧
        (flat S).real (onSection U (cube (base e i) e) ∩ E) ≤ ε*(lower β t ^ 2 * width β t ^ 2)) ∧
      (flat S).real (A.Q \ ⋃ i : F, onSection U (cell e i)) ≤
        D*t^(a/4) + (r.toReal/ε)*D*t^(a/4-9*β) := by
  intro e
  let L := {i | ∃ x ∈ A.Q \ E, U.coord x ∈ cell e i}
  let q := ε*(lower β t ^ 2 * width β t ^ 2)
  let m := fun i => (flat S).real (onSection U (cube (base e i) e) ∩ E)
  let F := {i ∈ L | m i ≤ q}
  let Z := {i ∈ L | q < m i}
  have he : 0 < e := Real.rpow_pos_of_pos ht _
  have hh (i) (hi : i ∈ L) : cube (base e i) e ⊆ U.target ∧
      onSection U (cube (base e i) e) ⊆ G := by
    obtain ⟨x,hx',hc⟩ := hi
    exact hx _ ⟨x,hx'.1,cell_subset e i hc⟩
  have hf := finite_cells hk he hl hv hh
  have hZ := discard_cells hk ht hl hu hε hv hE hm (β := β) (F := Z)
    (fun i hi => ⟨(hh i hi.1).1,(hh i hi.1).2,hi.2.le⟩)
  refine ⟨F,hf.subset (fun _ hi => hi.1),fun _ hi => hi,?_⟩
  have hs : A.Q \ (⋃ i : F, onSection U (cell e i)) ⊆
      E ∪ ⋃ i : Z, onSection U (cell e i) := by
    intro x h
    by_cases hx' : x ∈ E
    · exact .inl hx'
    let i := (locate e (U.coord x).1,locate e (U.coord x).2)
    have hc : U.coord x ∈ cell e i := (cell_iff he _ _).mpr rfl
    have hi : i ∈ L := ⟨x,⟨h.1,hx'⟩,hc⟩
    have hu' : x ∈ onSection U (cell e i) :=
      ⟨⟨hU h.1,regular_subset S (A.inside h.1)⟩,hc⟩
    rcases le_or_gt (m i) q with hq | hq
    · exact (h.2 (mem_iUnion.mpr ⟨⟨i,hi,hq⟩,hu'⟩)).elim
    exact .inr (mem_iUnion.mpr ⟨⟨i,hi,hq⟩,hu'⟩)
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add hm hZ.2))

end Flows.Billiards3D.Section.Tiles
