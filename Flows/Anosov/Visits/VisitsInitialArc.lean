module

public import Flows.Anosov.Visits.VisitsTrackedWidth

/-! # Initial arcs expanding at prescribed times -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a b r x y : ℝ} {U : Passage.Box A} {J : Set ℝ} {n : ℕ}

/-- Continuity on the initial arc.
Read the lifted height continuously on the initial interval. -/
theorem continuous_arc (h : Lifted U x y a b J r) :
    ContinuousOn (arc U x y) (Icc a b) := by
  have hab := h.first.1.trans h.first.2
  have hi := U.toWindow.heights.regular.horizontal a (h.horizontal (left_mem_Icc.mpr hab))
    b (h.horizontal (right_mem_Icc.mpr hab)) y (h.vertical h.second)
  have hx : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact h.first
  have hc := intervalIntegral.continuousOn_primitive_interval' hi hx
  rw [uIcc_of_le hab] at hc
  have ht : ContinuousOn (arcTime U x y) (Icc a b) := by
    unfold arcTime
    simp only [advance,height,integral_x]
    exact continuousOn_const.sub hc
  exact U.b.symm.continuousOn.comp
    ((continuousOn_id.prodMk continuousOn_const).prodMk ht) (fun z hz =>
      U.outer (h.fits z hz z hz y h.second y h.second).1.1)

/-- Arcs for all large times.
Choose a terminal threshold smaller than the prescribed scale. -/
theorem initial_arc (P : Parameters A) {R : ℝ} (hR : 0 < R) :
    ∃ δ l : ℝ, 0 < δ ∧ 0 < l ∧
    ∀ U ∈ P.s, ∀ (x y b : ℝ) (J : Set ℝ), x < b → y ∈ J →
      Icc x b ⊆ ball (0:ℝ) U.r → J ⊆ ball (0:ℝ) U.r →
      Icc x b ⊆ ball x δ → J ⊆ ball y δ →
      ∀ᶠ n : ℕ in atTop, ∃ d ∈ Ioc x b, ∃ (B : Slice U n P.r) (S : Itinerary A n),
        B.Tracks P.s S ∧ B.I = Icc x d ∧ B.J = J ∧ B.point = lifted U x y ∧
        (∀ u ∈ B.I, ∀ z ∈ B.J, S.follows (B.point u z)) ∧
        Reached (P := P) B S x d l ∧ TerminalArc A (arc U x y) (Icc x d) n R ∧
        ContinuousOn (arc U x y) (Icc x d) ∧
        ∀ u ∈ Icc x d, ((u,y),arcTime U x y u) ∈ U.b.target := by
  obtain ⟨δ,r,C,hδ,hr,hC,ht⟩ := tracked_width P hR
  obtain ⟨ε,hε,hs⟩ := short_rectangles P.s P.nonempty zero_lt_one
  refine ⟨min δ ε,r/C,lt_min hδ hε,div_pos hr hC,?_⟩
  intro U hu x y b J hxb hy hi hj hi' hj'
  have H := hs U hu _ _ x b J (left_mem_Icc.mpr hxb.le) hy hi hj
    (hi'.trans (ball_subset_ball (min_le_right _ _)))
    (hj'.trans (ball_subset_ball (min_le_right _ _)))
  have hc := continuous_arc H
  filter_upwards [fixed_expansion A hc hxb hr] with n hn
  obtain ⟨d,hd,hf,he⟩ := hn
  have hs' := Icc_subset_Icc (le_refl x) hd.2
  obtain ⟨B,S,hB,hI,hJ,hp,hF,hL,hT⟩ := ht U hu x y x d J (left_mem_Icc.mpr hd.1.le)
    hy (hs'.trans hi) hj (hs'.trans (hi'.trans (ball_subset_ball (min_le_left _ _))))
    (hj'.trans (ball_subset_ball (min_le_left _ _))) hd.1 n r hr hf he
  exact ⟨d,hd,B,S,hB,hI,hJ,hp,hF,hL,hT,hc.mono hs',fun u h =>
    U.outer (H.fits u (hs' h) u (hs' h) y hy y hy).1.1⟩

end Flows.Anosov.Visits
