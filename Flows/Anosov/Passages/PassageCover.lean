module

public import Flows.Anosov.Passages.PassageSegment

/-! # Uniform neighborhoods of overlaps -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p : M}

section
open Box
variable (U V : Box A)

/-- Inner closed box.
Include the boundary of the inner open box. -/
def Box.inner := U.b.source ∩ U.b ⁻¹' closedBall 0 U.r

/-- Inclusion of the open box.
Use inclusion of the coordinate balls. -/
theorem Box.core_inner : U.core ⊆ U.inner :=
  fun _ h => ⟨h.1,ball_subset_closedBall h.2⟩

/-- Compactness of the inner closed box.
Apply the inverse chart to a compact ball. -/
theorem Box.compact_inner : IsCompact U.inner := by
  have ht : closedBall 0 U.r ⊆ U.b.target :=
    (closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r)).trans U.outer
  have he : U.inner = U.b.symm '' closedBall 0 U.r := by
    ext x
    constructor
    · exact fun h => ⟨U.b x,h.2,U.b.left_inv h.1⟩
    rintro ⟨z,hz,rfl⟩
    refine ⟨U.b.map_target (ht hz),?_⟩
    change U.b (U.b.symm z) ∈ closedBall 0 U.r
    rwa [U.b.right_inv (ht hz)]
  rw [he]
  exact (isCompact_closedBall _ _).image_of_continuousOn (U.b.symm.continuousOn.mono ht)

/-- Uniform overlap radius.
Work on the compact overlap where the time map lands in the second closed box. -/
theorem Box.overlap_radius :
    ∃ δ > 0, ∀ p ∈ U.core, A.act 1 p ∈ V.core →
      ∃ z r, ball z r ⊆ domain A U.b V.b 1 ∧
        ∀ q ∈ ball p δ, q ∈ U.outerBox ∧ U.b q ∈ ball z r := by
  let K := U.inner ∩ A.act 1 ⁻¹' V.inner
  have hc : IsCompact K := U.compact_inner.inter_right
    (V.compact_inner.isClosed.preimage (A.spatial 1).continuous)
  let D := domain A U.b V.b 1 ∩ ball 0 (2*U.r)
  have hd : IsOpen D := (open_domain _ _ _ _).inter isOpen_ball
  have h : ∀ p : K, ∃ r > 0, ball (U.b p.val) r ⊆ D := by
    intro p
    apply isOpen_iff.mp hd
    obtain ⟨hu,hv⟩ := p.property
    refine ⟨⟨U.b.map_source hu.1,?_⟩,?_⟩
    · change A.act 1 (U.b.symm (U.b p.val)) ∈ V.b.source
      rw [U.b.left_inv hu.1]
      exact hv.1
    exact closedBall_subset_ball (by linarith [U.pos] : U.r < 2*U.r) hu.2
  choose r hr hs using h
  let c (p : K) := U.b.source ∩ U.b ⁻¹' ball (U.b p.val) (r p)
  have ho : ∀ p, IsOpen (c p) := fun _ => U.b.isOpen_inter_preimage isOpen_ball
  have hk : K ⊆ ⋃ p, c p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hp.1.1,mem_ball_self (x := U.b p) (hr ⟨p,hp⟩)⟩
  obtain ⟨δ,hδ,hl⟩ := lebesgue_number_lemma_of_metric hc ho hk
  refine ⟨δ,hδ,?_⟩
  intro p hp hq
  obtain ⟨u,hu⟩ := hl p ⟨U.core_inner hp,V.core_inner hq⟩
  refine ⟨_,r u,(hs u).trans inter_subset_left,?_⟩
  intro q hq'
  exact ⟨⟨(hu hq').1,ball_subset_closedBall (hs u (hu hq').2).2⟩,(hu hq').2⟩

end
end Flows.Anosov.Passage
