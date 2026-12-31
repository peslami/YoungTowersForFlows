module

public import Flows.Anosov.Visits.VisitsFixedExpansion

/-! # Tracking after a prescribed amount of expansion -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a b r x y : ℝ} {U : Passage.Box A} {J : Set ℝ} {n : ℕ}

/-- Terminal length before enlarging the scale.
Preserve the original length bound in the enlarged slice. -/
theorem terminal_before_widen (B : Slice U n r) (hi : B.I = Icc a b)
    (hp : B.point = lifted U x y) (hz : B.point B.x₀ B.y₀ = disk U.b (x,y))
    (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r) :
    TerminalArc A (arc U x y) (Icc a b) n r := by
  have ht := U.toWindow.disk_target (z := (x,y)) ⟨subset_closure hx,subset_closure hy⟩
  have hd := B.labels _ B.hx _ B.hy
  rw [hz,disk,U.b.right_inv ht] at hd
  have he : B.y₀ = y := (congrArg Prod.snd hd).symm
  intro u hu v hv
  have hl := B.unstable _ (hi.ge hu) _ (hi.ge hv)
  rw [he,hp,lifted_arc,lifted_arc] at hl
  exact hl

/-- Tracked rectangle at fixed time.
Combine a terminal lower width with the upper length bound. -/
theorem tracked_width (P : Parameters A) {R : ℝ} (hR : 0 < R) :
    ∃ δ r C : ℝ, 0 < δ ∧ 0 < r ∧ 0 < C ∧
    ∀ U ∈ P.s, ∀ (x y a b : ℝ) (J : Set ℝ), x ∈ Icc a b → y ∈ J →
      Icc a b ⊆ ball (0:ℝ) U.r → J ⊆ ball (0:ℝ) U.r →
      Icc a b ⊆ ball x δ → J ⊆ ball y δ → a < b → ∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
      Reaches A (arc U x y '' Icc a b) (b-a) ρ n →
      (∀ p ∈ arc U x y '' Icc a b, (b-a)*A.un n p ≤ r) →
      ∃ (B : Slice U n P.r) (S : Itinerary A n), B.Tracks P.s S ∧
        B.I = Icc a b ∧ B.J = J ∧ B.point = lifted U x y ∧
        (∀ u ∈ B.I, ∀ z ∈ B.J, S.follows (B.point u z)) ∧
        Reached (P := P) B S a b (ρ/C) ∧ TerminalArc A (arc U x y) (Icc a b) n R := by
  obtain ⟨l,hl,hl',ht⟩ := P.track_lifts
  have hm := lt_min hl hR
  obtain ⟨δ,hδ,hs⟩ := short_rectangles P.s P.nonempty hm
  obtain ⟨D,hD,hc⟩ := arc_scale P.s P.nonempty
  have hd := zero_lt_one.trans_le hD
  refine ⟨δ,min l R/D,D^2 * exp P.osc,hδ,div_pos hm hd,by positivity,?_⟩
  intro U hu x y a b J hx hy hi hj hi' hj' hab n ρ hρ hr he
  have H := hs U hu _ _ a b J hx hy hi hj hi' hj'
  obtain ⟨hp,hz⟩ := core_disk (U := U) (hi hx) (hj hy)
  obtain ⟨T,hT⟩ := ht U hu _ hp hz
  obtain ⟨B,hB,hJ,hp',ha⟩ := H.slice hd (hc U hu) he
  obtain ⟨hS,hf⟩ := hT n (widen B (min_le_left _ _)) ha
  exact ⟨_,_,hS,hB,hJ,hp',hf,terminal_width hd hρ hc hS hf hB.ge (hJ.ge hy) hp' hab hr,
    terminal_before_widen (widen B (min_le_right _ _)) hB hp' ha (hi hx) (hj hy)⟩

end Flows.Anosov.Visits
