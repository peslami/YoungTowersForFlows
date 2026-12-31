module

public import Flows.Anosov.Sections.SectionForward

/-! # Endpoint intervals of the return rectangle -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- Both endpoints with the same enclosing interval. -/
theorem side_pair (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0) (hl : A.lateArcs b) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → ∃ l u : ℝ,
      Icc (-r) r ⊆ Icc l u ∧ Icc l u ⊆ Icc (-2*r) (2*r) ∧
      ∀ x ∈ frontier (Icc l u), ∀ y ∈ Icc (-2*r) (2*r), ∀ t : ℝ, 0 < t →
        A.act t (disk b (x,y)) ∉ diskSquare b r := by
  obtain ⟨a,ha,h⟩ := forward_sides hb h₀ hp hl
  refine ⟨a,ha,?_⟩
  intro r hr hr'
  obtain ⟨l,hl,hl'⟩ := h r hr hr' _ (Or.inl rfl)
  obtain ⟨u,hu,hu'⟩ := h r hr hr' _ (Or.inr rfl)
  refine ⟨l,u,Icc_subset_Icc hl.2 hu.1,Icc_subset_Icc hl.1 hu.2,?_⟩
  rw [frontier_Icc (show l ≤ u by linarith [hl.2,hu.1])]
  intro x hx
  rcases mem_insert_iff.mp hx with rfl|hxu
  · exact hl'
  rw [mem_singleton_iff.mp hxu]
  exact hu'

/-- For Lemma 16.1. The four sides from late arc avoidance.
The center is nonperiodic. Each direction supplies only the two
reference arcs, without any condition on the other two sides. -/
theorem rectangle_of_late_arcs (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0)
    (hf : A.lateArcs b) (hg : A.backward.lateArcs (reverseBox b)) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → ∃ l u d e : ℝ,
      let I := Icc l u
      let J := Icc d e
      let R := I ×ˢ J
      Icc (-r) r ×ˢ Icc (-r) r ⊆ R ∧ R ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) ∧
      (∀ z ∈ R, (z,(0:ℝ)) ∈ b.target) ∧
      (∀ z ∈ frontier I ×ˢ J, ∀ t : ℝ, 0 < t → A.act t (disk b z) ∉ disk b '' R) ∧
      (∀ z ∈ I ×ˢ frontier J, ∀ t : ℝ, t < 0 → A.act t (disk b z) ∉ disk b '' R) := by
  have h₁ : (0:Coordinates) ∈ (reverseBox b).target := by
    refine ⟨mem_univ _,?_⟩
    change reverseLabels.symm 0 ∈ b.target
    rwa [map_zero]
  obtain ⟨s,hs,hs'⟩ := side_pair hb h₀ hp hf
  obtain ⟨v,hv,hv'⟩ := side_pair (reverse_adapted hb) h₁ (reverse_nonperiodic hp) hg
  obtain ⟨w,hw,hw'⟩ := nhds_basis_closedBall.mem_iff.mp (b.open_target.mem_nhds h₀)
  refine ⟨min s (min v (w/2)),lt_min hs (lt_min hv (half_pos hw)),?_⟩
  intro r hr ha
  obtain ⟨rs,rvw⟩ := le_min_iff.mp ha
  obtain ⟨rv,rw'⟩ := le_min_iff.mp rvw
  obtain ⟨l,u,hi,hi',hx⟩ := hs' r hr rs
  obtain ⟨d,e,hj,hj',hy⟩ := hv' r hr rv
  have ho (z : ℝ × ℝ) (hz : z ∈ Icc l u ×ˢ Icc d e) :=
    in_outer (hi' hz.1) (hj' hz.2)
  have hR : disk b '' (Icc l u ×ˢ Icc d e) ⊆ diskSquare b r :=
    image_mono (fun {z} => ho z)
  refine ⟨l,u,d,e,prod_mono hi hj,prod_mono hi' hj',?_,?_,?_⟩
  · intro z hz
    apply hw'
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le ((mem_closedBall.mp (ho z hz)).trans (by linarith))
      (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; exact hw.le)
  · rintro ⟨x,y⟩ hz t ht hm
    exact hx x hz.1 y (hj' hz.2) t ht (hR hm)
  rintro ⟨x,y⟩ hz t ht hm
  have hn := hy y hz.2 x (hi' hz.1) (-t) (neg_pos.mpr ht)
  rw [reverse_disk,backward_act,neg_neg,reverse_square] at hn
  exact hn (hR hm)

end Flows.Anosov.Flow
