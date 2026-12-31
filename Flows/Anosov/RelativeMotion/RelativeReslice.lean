module

public import Flows.Anosov.RelativeMotion.RelativeRealize

/-! # Comparing given and chosen passages -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Nearby passages.
Retain the reference disks through each fixed initial segment. -/
def Nearby (P : Parameters A) (U : Box A) (T : Chain A) (x : ℝ)
    (J : Set ℝ) (l l' : ℝ) :=
  ∀ m : ℕ, ∃ ε > 0, ∀ a ∈ ball x ε, ∀ b : ℝ, b-a < ε →
    Icc a b ⊆ ball (0:ℝ) U.r →
    ∀ n (R : Slice U n P.r) (S : Itinerary A n), R.Tracks P.s S →
      Reached (P := P) R S a b l → J ⊆ R.J →
      ∃ k > m, k ≤ n ∧ ∃ D : Chain A, T.Agree D m ∧ ∃ R' : Slice U k P.r,
        R'.Tracks P.s (D.cut k) ∧ R'.I = Icc a b ∧ R'.J = J ∧
          Reached (P := P) R' (D.cut k) a b l'

/-- Uniform choice of stable radius.
Choose the stable radius before prescribing the terminal width. -/
theorem Parameters.uniform_reslice (P : Parameters A) :
    ∃ σ > 0, ∀ l : ℝ, 0 < l → ∃ l₀ l' : ℝ, 0 < l₀ ∧ 0 < l' ∧ ∀ U ∈ P.s,
      ∀ x ∈ ball (0:ℝ) U.r, ∀ y ∈ ball (0:ℝ) U.r,
      ∃ T : Chain A, ∀ J ⊆ ball (0:ℝ) U.r, y ∈ J → J ⊆ ball y σ →
        Stops P U T x J l₀ ∧ Nearby P U T x J l l' := by
  obtain ⟨r,hr,hr',ht⟩ := P.retain
  obtain ⟨δ,l₀,hδ,hl₀,hs⟩ := P.prepared_stops hr hr'
  obtain ⟨σ,hσ,hf⟩ := short_rectangles P.s P.nonempty hr
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hC' := zero_lt_one.trans_le hC
  refine ⟨min δ σ,lt_min hδ hσ,?_⟩
  intro l hl
  obtain ⟨ρ,hρ,hg⟩ := P.stop_before hl (div_pos hr hC')
  refine ⟨l₀,ρ/(C^2 * exp P.osc),hl₀,by positivity,?_⟩
  intro U hu x hx y hy
  obtain ⟨T,hT,hD⟩ := ht U hu _ hx _ hy
  refine ⟨T,?_⟩
  intro J hJ hj hb
  refine ⟨hs U hu _ hx _ hy T hT J hJ hj (hb.trans (ball_subset_ball (min_le_left _ _))),?_⟩
  intro m
  obtain ⟨e,he,he'⟩ := Metric.mem_nhds_iff.mp (hD m)
  obtain ⟨v,hv,hv'⟩ := Metric.mem_nhdsWithin_iff.mp (hg m)
  refine ⟨min e (min v σ),lt_min he (lt_min hv hσ),?_⟩
  intro a ha b hw hi n R S hR H hJ'
  obtain ⟨D,hA,hd⟩ := @he' a (ball_subset_ball (min_le_left _ _) ha)
  have hp := sub_pos.mpr H.order
  obtain ⟨hw',hw''⟩ := lt_min_iff.mp (lt_min_iff.mp hw).2
  have hw₀ : b-a ∈ ball (0:ℝ) v := by
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
  obtain ⟨k,hk,hn,hg',hf'⟩ :=
    @hv' (b-a) ⟨hw₀,hp.ne'⟩ U n R S hR a b H rfl y (hJ' hj)
  have hi' : Icc a b ⊆ ball a σ := by
    intro u hu
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact (sub_le_sub_right hu.2 _).trans_lt hw''
  have hL := hf U hu a y a b J (left_mem_Icc.mpr H.order.le) hj hi hJ hi'
    (hb.trans (ball_subset_ball (min_le_right _ _)))
  exact ⟨k,hk,hn,D,hA,hd.realize hu hC' hc hρ H.order hL hg' hf'⟩

/-- Comparison for a fixed width.
Use the same chain for the derivative and nearby passages. -/
theorem Parameters.reslice (P : Parameters A) {l : ℝ} (hl : 0 < l) :
    ∃ σ l₀ l' : ℝ, 0 < σ ∧ 0 < l₀ ∧ 0 < l' ∧ ∀ U ∈ P.s,
      ∀ x ∈ ball (0:ℝ) U.r, ∀ y ∈ ball (0:ℝ) U.r,
      ∃ T : Chain A, ∀ J ⊆ ball (0:ℝ) U.r, y ∈ J → J ⊆ ball y σ →
        Stops P U T x J l₀ ∧ Nearby P U T x J l l' := by
  obtain ⟨σ,hσ,h⟩ := P.uniform_reslice
  obtain ⟨l₀,l',h₀,h',H⟩ := h l hl
  exact ⟨σ,l₀,l',hσ,h₀,h',H⟩

end Flows.Anosov.Relative
