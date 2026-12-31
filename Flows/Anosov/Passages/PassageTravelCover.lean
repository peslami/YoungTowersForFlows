module

public import Flows.Anosov.Passages.PassageTravelBound

/-! # A finite covering of flight domains -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {η : ℝ}

section
open Box
variable (U V : Box A)

/-- Uniform control between two boxes.
Extract a finite cover of the compact overlap and combine its constants. -/
theorem Box.time_cover (hU : ∀ q ∈ U.outerBox, DiskAt A η U.b q)
    (hV : ∀ q ∈ V.outerBox, DiskAt A η V.b q)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p ∈ U.core, A.act 1 p ∈ V.core →
      ∃ z r, ball z r ⊆ domain A U.b V.b 1 ∧
        MixedBound η C (travel A U.b V.b (1+z.2)) z.1 r ∧
        ∀ q ∈ ball p δ, q ∈ U.outerBox ∧ U.b q ∈ ball z r := by
  classical
  let K := U.inner ∩ A.act 1 ⁻¹' V.inner
  have hc : IsCompact K := U.compact_inner.inter_right
    (V.compact_inner.isClosed.preimage (A.spatial 1).continuous)
  let D := domain A U.b V.b 1 ∩ ball 0 (2*U.r)
  have hd : IsOpen D := (open_domain _ _ _ _).inter isOpen_ball
  have h : ∀ p : K, ∃ r > 0, ball (U.b p.val) r ⊆ D := by
    intro p
    apply isOpen_iff.mp hd
    obtain ⟨h₁,h₂⟩ := p.property
    refine ⟨⟨U.b.map_source h₁.1,?_⟩,?_⟩
    · change A.act 1 (U.b.symm (U.b p.val)) ∈ V.b.source
      rw [U.b.left_inv h₁.1]
      exact h₂.1
    exact closedBall_subset_ball (by linarith [U.pos] : U.r < 2*U.r) h₁.2
  choose r hr hr' using h
  choose d hd' C hC hb using fun p : K =>
    U.time_ball V hU hV hu hs he he' p.property.1 p.property.2
  let c (p : K) := U.b.source ∩ U.b ⁻¹' ball (U.b p.val) (min (r p) (d p))
  have ho : ∀ p, IsOpen (c p) := fun _ => U.b.isOpen_inter_preimage isOpen_ball
  have hk : K ⊆ ⋃ p, c p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hp.1.1,mem_ball_self (x := U.b p)
      (lt_min (hr ⟨p,hp⟩) (hd' ⟨p,hp⟩))⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover c ho hk
  have hl : K ⊆ ⋃ p : t, c p.val := by
    intro p hp
    obtain ⟨u,hu',h'⟩ := mem_iUnion₂.mp (ht hp)
    exact mem_iUnion.mpr ⟨⟨u,hu'⟩,h'⟩
  obtain ⟨δ,hδ,hf⟩ := lebesgue_number_lemma_of_metric hc (fun p : t => ho p.val) hl
  refine ⟨δ,∑ u ∈ t, C u,hδ,Finset.sum_nonneg (fun u _ => hC u),?_⟩
  intro p hp hq
  obtain ⟨u,hh⟩ := hf p ⟨U.core_inner hp,V.core_inner hq⟩
  have hm := (ball_subset_ball (min_le_left (r u.val) (d u.val))).trans (hr' u.val)
  refine ⟨_,_,hm.trans inter_subset_left,(hb u.val).mono
    (Finset.single_le_sum (fun v _ => hC v) u.property) (min_le_right _ _),?_⟩
  intro q hq'
  exact ⟨⟨(hh hq').1,ball_subset_closedBall (hm (hh hq').2).2⟩,(hh hq').2⟩

end
end Flows.Anosov.Passage
