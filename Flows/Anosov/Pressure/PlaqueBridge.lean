module

public import Flows.Anosov.Pressure.PlaqueBridgeTracking
public import Flows.Anosov.Plante.PassageTimes

/-! # Uniform passages from short strong unstable arcs -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}

/-- Matching the horizontal label.
Both points with the common label lie in the prescribed neighborhood. -/
theorem label_window {z : M} (hz : z ∈ U.core) (hd : 0 < δ)
    {W : Set M} (ho : IsOpen W) (hw : z ∈ W) (hs : W ⊆ U.core) :
    ∃ V : Set M, IsOpen V ∧ z ∈ V ∧ V ⊆ W ∧
      ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine →
        ∀ p, D.point p ∈ V → ∀ y ∈ V, ∃ x : ℝ, dist p x < δ ∧
          D.point x ∈ W ∧ (U.b (D.point x)).1.1 = (U.b y).1.1 := by
  obtain ⟨r,hr,hW⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hw)
  obtain ⟨d,hd',h⟩ := exists_between (lt_min hd (half_pos hr))
  obtain ⟨ρ,hρ,hb⟩ := unstable_range U hd'
  let f := fun y : M => (U.b y).1.1
  have hc : ContinuousAt f z := (U.b.continuousAt hz.1).fst.fst
  obtain ⟨V,hV,hV',hz'⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds z (half_pos hr)) (hc (ball_mem_nhds (f z) (half_pos hρ))))
  refine ⟨V,hV',hz',fun _ hy => hW (ball_subset_ball (half_lt_self hr).le (hV hy).1),?_⟩
  intro a D hD p hp y hy
  have hI : MapsTo D.point (Icc (p-d) (p+d)) W := by
    intro x hx
    have hdx : dist x p ≤ d := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    have hd' := D.ambient 0 x p
    rw [A.zero,A.zero,D.initial] at hd'
    exact hW (mem_ball.mpr ((dist_triangle _ (D.point p) _).trans_lt
      (by linarith only [hd',hdx,(lt_min_iff.mp h).2,mem_ball.mp (hV hp).1])))
  have hi : MapsTo D.point (Icc (p-d) (p+d)) U.outerBox :=
    fun _ hx => U.inner_outer (U.core_inner (hs (hI hx)))
  have hy' : f y ∈ ball (f (D.point p)) ρ :=
    mem_ball.mpr ((dist_triangle_right _ _ (f z)).trans_lt
      (by linarith only [mem_ball.mp (hV hy).2,mem_ball.mp (hV hp).2]))
  obtain ⟨x,hx,hx'⟩ := hb D hD p hi hy'
  refine ⟨x,?_,hI hx,hx'⟩
  · rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hx.1,hx.2,(lt_min_iff.mp h).1]

/-- Projection onto each nearby unstable arc.
Given two points in a small neighborhood, read the unstable label
of the second point on the short arc through the first. -/
theorem local_projection (A : Flow M) (z : M) (hd : 0 < δ) (hε : 0 < ε) :
    ∃ V : Set M, IsOpen V ∧ z ∈ V ∧
      ∀ᶠ t : ℝ in atTop, ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine →
        ∀ p, D.point p ∈ V → ∀ y ∈ V,
          ∃ x : ℝ, dist p x < δ ∧ dist (A.act t (D.point x)) (A.act t y) < ε := by
  obtain ⟨U,hz,he⟩ := Passage.Box.around A z
  obtain ⟨W,ho,hw,hs,ht⟩ := near_projection hz he (half_pos hε)
  obtain ⟨V,hV,hz',hW,h⟩ := label_window hz hd ho hw hs
  refine ⟨V,hV,hz',?_⟩
  filter_upwards [ht] with t ht'
  intro a D hD p hp y hy
  obtain ⟨x,hx,hi,hx'⟩ := h D hD p hp y hy
  refine ⟨x,hx,?_⟩
  have hu := ht' _ hi
  rw [hx'] at hu
  have hv := ht' y (hW hy)
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add hu hv).trans_eq (add_halves ε))

/-- Uniform passage from every short unstable arc.
Apply topological mixing to open sets in a finite cover of the product
of the initial and terminal manifolds. Each sufficiently large time
works simultaneously for every unit line, center and target. -/
theorem uniform_passage (ht : A.TopMixing) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine →
      ∀ p : ℝ, ∀ m : M, ∃ x : ℝ, dist p x < δ ∧ dist (A.act t (D.point x)) m < ε := by
  classical
  let _ := A.compact
  have he : 0 < ε/3 := by positivity
  choose V ho hv hp using fun z : M => local_projection A z hd he
  let S := fun z : M × M => V z.1 ×ˢ ball z.2 (ε/3)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover S (fun z => (ho z.1).prod isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,hv z.1,mem_ball_self he⟩)
  have hm (z : M × M) : ∀ᶠ t : ℝ in atTop, ∃ y ∈ V z.1, A.act t y ∈ ball z.2 (ε/3) := by
    obtain ⟨T,hT⟩ := ht _ _ (ho z.1) ⟨_,hv z.1⟩ isOpen_ball ⟨_,mem_ball_self he⟩
    exact (eventually_ge_atTop T).mono hT
  filter_upwards [(eventually_all_finset s).mpr (fun z _ => (hp z.1).and (hm z))] with t h
  intro a D hD p m
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hs (mem_univ (D.point p,m)))
  obtain ⟨hh,y,hy,hy'⟩ := h z hz
  obtain ⟨x,hx,hx'⟩ := hh D hD p hz'.1 y hy
  refine ⟨x,hx,?_⟩
  have hl : dist m z.2 < ε/3 := hz'.2
  exact (dist_triangle _ (A.act t y) _).trans_lt (by
    linarith only [hx',mem_ball.mp hy',hl,dist_triangle_right (A.act t y) m z.2])

end Flows.Anosov.Flow.LeafDistance
