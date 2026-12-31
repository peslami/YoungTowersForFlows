module

public import Flows.Anosov.Passages.PassageTimeOverlap

/-! # Time estimates on arbitrary label subsets -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts Mixed
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {η C δ : ℝ} {L : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-- Hölder bound on realized labels.
Use the actual common derivative for both orders and all pairs of labels. -/
def TimeEstimate (η H : ℝ) (f : ℝ × ℝ → ℝ) (L : Set (ℝ × ℝ)) : Prop :=
  ∀ y ∈ L, Both f (rate f) y ∧ |rate f y| ≤ H ∧
    ∀ z ∈ L, |rate f y-rate f z| ≤ H * ‖y-z‖^η

/-- Passage from local to global bounds.
Use a local estimate for nearby labels and separate absolute bounds for distant labels. -/
theorem time_modulus (hδ : 0 < δ) (hC : 0 ≤ C) (he : 0 ≤ η)
    {D : Set (ℝ × ℝ)} (ho : IsOpen D) (hl : L ⊆ D)
    (hh : ∀ y ∈ L, ∃ g, MixedBound η C g y δ ∧ EqOn f g (D ∩ ball y δ)) :
    TimeEstimate η (max C (2*C/δ^η)) f L := by
  have point (y) (hy : y ∈ L) : Both f (rate f) y ∧ |rate f y| ≤ C ∧
      ∀ z ∈ L, dist z y < δ → |rate f y-rate f z| ≤ C * ‖y-z‖^η := by
    obtain ⟨g,⟨k,hk⟩,heq⟩ := hh y hy
    have h (z) (hz : z ∈ D ∩ ball y δ) : rate f z = k z ∧ Both f (rate f) z := by
      have hb : Both g k z := by
        filter_upwards [isOpen_ball.mem_nhds hz.2] with u hu
        exact ⟨(hk _ hu).1,(hk _ hu).2.1⟩
      exact rate_eq hb (((ho.inter isOpen_ball).eventually_mem hz).mono fun _ hu => heq hu)
    obtain ⟨ha,hb⟩ := h y ⟨hl hy,mem_ball_self hδ⟩
    obtain ⟨_,_,hc,hd⟩ := hk y (mem_ball_self hδ)
    refine ⟨hb,by rw [ha]; exact hc,?_⟩
    intro z hz hs
    rw [ha,(h z ⟨hl hz,hs⟩).1]
    exact hd _ hs
  intro y hy
  obtain ⟨ha,hb,hc⟩ := point y hy
  refine ⟨ha,hb.trans (le_max_left _ _),?_⟩
  intro z hz
  by_cases hs : dist z y < δ
  · exact (hc _ hz hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hd := le_of_not_gt hs
  rw [dist_comm,dist_eq_norm] at hd
  have hh' : 2*C/δ^η ≤ max C (2*C/δ^η) := le_max_right _ _
  have hm := (div_le_iff₀ (by positivity : 0 < δ^η)).mp hh'
  refine (abs_sub _ _).trans ((show |rate f y|+|rate f z| ≤ 2*C by
    linarith [(point z hz).2.1]).trans (hm.trans ?_))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hd he)
    (hC.trans (le_max_left _ _))

end Flows.Anosov.Passage
