module

public import Flows.Anosov.Passages.PassageLocalTimes

/-! # Uniform bounds at every height of an overlap -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {η : ℝ}

section
open Box
variable (U V : Box A)

/-- Uniform bounds on the compact overlap.
Combine local estimates and use the change of height identity on the smaller balls. -/
theorem Box.uniform_time (hU : ∀ q ∈ U.outerBox, DiskAt A η U.b q)
    (hV : ∀ q ∈ V.outerBox, DiskAt A η V.b q)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ z ∈ U.overlap V,
      MixedBound η C (travel A U.b V.b (1+z.2)) z.1 δ := by
  classical
  let K := U.overlap V
  by_cases hn : K.Nonempty
  · have h : ∀ z : K, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
        ball z.val r ⊆ domain A U.b V.b 1 ∧
        MixedBound η C (travel A U.b V.b (1+z.val.2)) z.val.1 r := by
      rintro ⟨z,hz⟩
      obtain ⟨a,ha,ha'⟩ := isOpen_iff.mp (open_domain _ _ _ _) z (U.overlap_domain V hz)
      obtain ⟨p,hp,rfl⟩ := hz
      obtain ⟨b,hb,C,hC,hb'⟩ := U.time_outer V hU hV hu hs he he' hp.1 hp.2
      exact ⟨min a b,C,lt_min ha hb,hC,(ball_subset_ball (min_le_left _ _)).trans ha',
        hb'.mono le_rfl (min_le_right _ _)⟩
    choose r C hr hC hd hk using h
    obtain ⟨s,ht⟩ := (U.compact_overlap V).elim_finite_subcover
      (fun z : K => ball z.val (r z/2)) (fun _ => isOpen_ball)
      (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr ⟨z,hz⟩))⟩)
    obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp (ht hn.choose_spec)
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image s r ⟨a,ha⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image s C ⟨a,ha⟩
    refine ⟨r i/2,C j,half_pos (hr i),hC j,?_⟩
    intro z hz
    obtain ⟨w,hw,hm⟩ := mem_iUnion₂.mp (ht hz)
    have hw' := mem_ball.mp hm
    have hz' : z ∈ ball w.val (r w) :=
      mem_ball.mpr (hw'.trans (half_lt_self (hr w)))
    have ha' : ball z.1 (r i/2) ⊆ ball w.val.1 (r w) := by
      rw [Prod.dist_eq] at hw'
      intro y hy
      rw [mem_ball]
      linarith [(max_lt_iff.mp hw').1,mem_ball.mp hy,hi w hw,dist_triangle y z.1 w.val.1]
    exact ((hk w).mono (hj w hw) le_rfl).restrict ha'
      ((travel_height U.adapted V.adapted (hd w) hz').mono ha')
  exact ⟨1,0,zero_lt_one,le_rfl,fun z hz => (hn ⟨z,hz⟩).elim⟩

end
end Flows.Anosov.Passage
