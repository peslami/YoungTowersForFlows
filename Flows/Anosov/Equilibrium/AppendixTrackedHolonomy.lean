module

public import Flows.Anosov.Equilibrium.AppendixTerminalArcs
public import Flows.Anosov.Sections.SectionSpeed

/-! # Terminal length under a continuous stable holonomy -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r η R : ℝ} {C : Set (LeafDistance A ℝ a)} {D E : LeafDistance A ℝ a}
    {f s : ℝ → ℝ} {U W : Set ℝ} {x : ℝ}

/-- Uniform closeness at the corrected terminal time.
Freeze the shift at the center. Shrinking places the entire intervening interval
in a neighborhood where the two shifts differ by a prescribed tolerance. -/
theorem terminal_close (ha : 0 < a) (hU : U ∈ 𝓝 x)
    (hR : 0 ≤ R) (hs : ContinuousOn s U)
    (ht : ∀ p ∈ U, A.Tracks (D.point p) (E.point (f p)) (s p) a R)
    (r : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ V ∈ 𝓝 x, ∃ L : ℝ, ∀ p ∈ V, ∀ t ≥ L, ∀ q, D.d t p q < r →
      uIcc p q ⊆ U ∧ ∀ z ∈ uIcc p q,
        dist (A.act t (D.point z)) (A.act (t-s p) (E.point (f z))) < ε := by
  obtain ⟨K,hK,hk⟩ := A.orbit_speed
  let d := ε/4/K
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨ρ,hρ,hg⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (hs.continuousAt hU (ball_mem_nhds (s x) hd)))
  obtain ⟨b,hb,hb'⟩ := contraction_time ha R (half_pos he)
  have hu : Tendsto (fun t : ℝ => exp (-a*t)*r) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const r
  obtain ⟨L,hl⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    (hu.eventually (gt_mem_nhds (half_pos hρ))))
  refine ⟨ball x (ρ/2),ball_mem_nhds _ (half_pos hρ),max L (b+s x+d),?_⟩
  intro p hp t hL q hq
  obtain ⟨h₀,h₁⟩ := hl t (max_le_iff.mp hL).1
  have h₂ := (D.radius h₀ hq).trans h₁
  have hh (z) (hz : z ∈ uIcc p q) : z ∈ U ∧ dist (s z) (s x) < d := by
    apply hg
    rw [mem_ball]
    exact lt_of_le_of_lt (dist_triangle_left z x p)
      ((add_lt_add ((Real.dist_left_le_of_mem_uIcc hz).trans_lt h₂)
        (show dist p x < ρ/2 from hp)).trans_eq (add_halves ρ))
  refine ⟨fun z hz => (hh z hz).1,?_⟩
  intro z hz
  have hp' := (hh p left_mem_uIcc).2
  have hz' := (hh z hz).2
  have ht' : b ≤ t-s p := by
    rw [Real.dist_eq,abs_lt] at hp'
    linarith [(max_le_iff.mp hL).2]
  have he' : R * exp (-a*(t-s p)) < ε/2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht' (neg_nonpos.mpr ha.le))) hR).trans_lt hb'
  have h₃ := (ht z (hh z hz).1 (t-s p) (hb.trans ht')).trans_lt he'
  have h₄ : dist (A.act t (D.point z)) (A.act (t-s p+s z) (D.point z)) < ε/2 := by
    refine (hk _ _ _).trans_lt ?_
    rw [show t - (t-s p+s z) = s p-s z by ring,← Real.dist_eq]
    have he'' : K*d = ε/4 := mul_div_cancel₀ _ hK.ne'
    have hm := mul_lt_mul_of_pos_left ((dist_triangle_right (s p) (s z) (s x)).trans_lt
      (add_lt_add hp' hz')) hK
    linarith
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add h₄ h₃).trans_eq (add_halves ε))

end Flows.Anosov.Flow.LeafDistance
