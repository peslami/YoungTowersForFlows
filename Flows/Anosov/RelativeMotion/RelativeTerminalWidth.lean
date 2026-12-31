module

public import Flows.Anosov.RelativeMotion.RelativeLifted

/-! # Terminal separation and initial scales -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {x y r C c d ρ : ℝ} {J : Set ℝ} {n : ℕ} {P : Parameters A}
    {R : Slice U n P.r} {S : Itinerary A n}

/-- Terminal width.
Combine the expansion threshold with distortion of the first coordinate. -/
theorem terminal_width (hC : 0 < C) (hρ : 0 < ρ)
    (hc : ∀ W ∈ P.s, ∀ p ∈ W.outerBox, Compares A W.b C p)
    (h : R.Tracks P.s S) (hf : ∀ u ∈ R.I, ∀ z ∈ R.J, S.follows (R.point u z))
    (hi : Icc c d ⊆ R.I) (hy : y ∈ R.J) (he : R.point = lifted U x y)
    (hd : c < d) (ht : Reaches A (arc U x y '' Icc c d) (d-c) ρ n) :
    Reached (P := P) R S c d (ρ / (C^2 * exp P.osc)) := by
  obtain ⟨_,⟨u,hu,rfl⟩,ht⟩ := ht
  have hp := hf u (hi hu) y hy
  have hb := first_lower hC.le hp (hc _ (h.2.1 0 (Nat.zero_le _)) _ (S.start hp))
    (hc _ (h.2.1 n le_rfl) _ (hp.1 n le_rfl))
  rw [h.1,R.labels _ (hi hu) _ hy,he,lifted_arc] at hb
  have hw := (width (P.regular h).1 hd hi (hi hu) (P.distortion h le_rfl)).2
  refine ⟨by positivity,hd,hi,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [abs_of_pos (sub_pos.mpr hd)] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hd.le)).trans ?_)
  rw [mul_comm (d-c),mul_assoc,mul_comm _ (C^2 * _),mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

/-- Short rectangles.
Use the common radius for the required lifted segments. -/
theorem short_rectangles (s : Finset (Box A)) (hn : s.Nonempty) (hr : 0 < r) :
    ∃ δ > 0, ∀ U ∈ s, ∀ x y c d : ℝ, ∀ J : Set ℝ, x ∈ Icc c d → y ∈ J →
      Icc c d ⊆ ball (0:ℝ) U.r → J ⊆ ball (0:ℝ) U.r →
      Icc c d ⊆ ball x δ → J ⊆ ball y δ → Lifted U x y c d J r := by
  obtain ⟨δ,hδ,h⟩ := segments s hn hr
  refine ⟨δ,hδ,?_⟩
  intro U hu x y c d J hx hy hI hJ hi hj
  have hp : (x,y) ∈ closedBall (0:ℝ × ℝ) U.r := by
    apply ball_subset_closedBall
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (hI hx) (hJ hy)
  have hs {u z} (ha : u ∈ Icc c d) (hb : z ∈ J) : (u,z) ∈ ball (x,y) δ := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (hi ha) (hj hb)
  refine ⟨hx,hy,hI,hJ,?_⟩
  intro u ha v hb z hz w hw
  have hm := h U hu _ hp _ (hs ha hy)
  exact ⟨hm _ (hs ha hz) _ (hs ha hw),hm _ (hs hb hy) _ (hs hb hy)⟩

end Flows.Anosov.Relative
