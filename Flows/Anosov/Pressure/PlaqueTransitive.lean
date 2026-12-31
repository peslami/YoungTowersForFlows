module

public import Flows.Anosov.Pressure.PlaqueBridge
public import Flows.Anosov.Plante.PlanteJoining

/-! # A finite set of passage times for a transitive flow -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}

/-- Finitely many late passages.
Cover the product of the initial and terminal manifolds by open rectangles.
Choose one passage per rectangle, late enough to track the initial point
on every prescribed unstable arc through that rectangle. -/
theorem finite_passages (ht : A.Transitive) (hd : 0 < δ) (hε : 0 < ε) (s : ℝ) :
    ∃ S : Finset ℝ, (∀ t ∈ S, s ≤ t) ∧
      ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine →
        ∀ (p : ℝ) (m : M), ∃ t ∈ S, ∃ x : ℝ, dist p x < δ ∧ dist (A.act t (D.point x)) m < ε := by
  classical
  let _ := A.compact
  have he : 0 < ε/3 := by positivity
  choose V ho hv hp using fun z : M => local_projection A z hd he
  choose T hT using fun z => eventually_atTop.mp (hp z)
  let W := fun z : M × M => V z.1 ×ˢ ball z.2 (ε/3)
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover W (fun z => (ho z.1).prod isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,hv z.1,mem_ball_self he⟩)
  choose t hb h using fun z : M × M => Plante.late ht (ho z.1) ⟨_,hv z.1⟩
    isOpen_ball ⟨z.2,mem_ball_self he⟩ (max s (T z.1))
  refine ⟨F.image t,?_,?_⟩
  · intro v hv
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
    exact (le_max_left _ _).trans (hb z)
  intro a D hD p m
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hF (mem_univ (D.point p,m)))
  obtain ⟨y,hy,hy'⟩ := h z
  obtain ⟨x,hx,hx'⟩ := hT z.1 (t z) ((le_max_right _ _).trans (hb z)) D hD p hz'.1 y hy
  refine ⟨t z,Finset.mem_image_of_mem t hz,x,hx,?_⟩
  have hl : dist m z.2 < ε/3 := hz'.2
  exact (dist_triangle _ (A.act (t z) y) _).trans_lt (by
    linarith only [hx',mem_ball.mp hy',hl,dist_triangle_right (A.act (t z) y) m z.2])

/-- Uniform upper bound on delay.
The duration may depend on the source and the target. The lower
and upper bounds are fixed before choosing either. -/
theorem bounded_passages (ht : A.Transitive) (hd : 0 < δ) (hε : 0 < ε) (s : ℝ) :
    ∃ L ≥ s, ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine →
      ∀ (p : ℝ) (m : M), ∃ t ∈ Icc s L, ∃ x : ℝ,
        dist p x < δ ∧ dist (A.act t (D.point x)) m < ε := by
  obtain ⟨S,hs,h⟩ := finite_passages ht hd hε s
  obtain ⟨L,hL⟩ := S.finite_toSet.bddAbove
  refine ⟨max s L,le_max_left _ _,?_⟩
  intro a D hD p m
  obtain ⟨t,ht',hh⟩ := h D hD p m
  exact ⟨t,⟨hs t ht',(hL ht').trans (le_max_right _ _)⟩,hh⟩

end Flows.Anosov.Flow.LeafDistance

namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Transitivity in reversed time.
Exchange the two open sets and reverse the resulting orbit segment. -/
theorem Transitive.backward (ht : A.Transitive) : A.backward.Transitive := by
  intro U V hu hp hv hq
  obtain ⟨t,hs,x,hx,hy⟩ := ht V U hv hq hu hp
  refine ⟨t,hs,A.act t x,hy,?_⟩
  rwa [backward_act,A.add,neg_add_cancel,A.zero]

end Flows.Anosov.Flow
