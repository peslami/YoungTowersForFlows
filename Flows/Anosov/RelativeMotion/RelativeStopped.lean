module

public import Flows.Anosov.RelativeMotion.RelativeTerminalWidth

/-! # Stopped passages on shrinking initial intervals -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Stopped passage property.
Allow a prescribed lower bound on the depth of the passage. -/
def Stops (P : Parameters A) (U : Box A) (T : Chain A) (x : ℝ) (J : Set ℝ) (l : ℝ) :=
  ∀ m : ℕ, ∀ᶠ h in 𝓝[≠] (0:ℝ), ∃ n > m, ∃ R : Slice U n P.r,
    R.Tracks P.s (T.cut n) ∧ R.I = uIcc x (x+h) ∧ R.J = J ∧
      ∃ c d, R.I = Icc c d ∧ d-c = |h| ∧ Reached (P := P) R (T.cut n) c d l

/-- Stopping along one chain.
Choose a common positive terminal width for every sufficiently short initial interval. -/
theorem Parameters.stopped (P : Parameters A) :
    ∃ δ l : ℝ, 0 < δ ∧ 0 < l ∧ ∀ U ∈ P.s, ∀ x ∈ ball (0:ℝ) U.r,
      ∀ y ∈ ball (0:ℝ) U.r, ∃ T : Chain A, ∀ J ⊆ ball (0:ℝ) U.r,
        y ∈ J → J ⊆ ball y δ → Stops P U T x J l := by
  obtain ⟨r,hr,hr',ht⟩ := P.track_lifts
  obtain ⟨δ,hδ,hs⟩ := short_rectangles P.s P.nonempty hr
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨ρ,hρ,h⟩ := stopping A (div_pos hr hC')
  refine ⟨δ,ρ/(C^2 * exp P.osc),hδ,by positivity,?_⟩
  intro U hu x hx y hy
  obtain ⟨hp,hz⟩ := core_disk (U := U) hx hy
  obtain ⟨T,hT⟩ := ht U hu _ hp hz
  refine ⟨T,?_⟩
  intro J hJ hj hb m
  have hn : Tendsto (fun w : ℝ => x+w) (𝓝[≠] 0) (𝓝 x) := by
    have hn : Tendsto (fun w : ℝ => w) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hn.const_add x
  filter_upwards [h m,hn (isOpen_ball.mem_nhds hx),hn (ball_mem_nhds x hδ),
    self_mem_nhdsWithin] with w hw h₁ h₂ h₃
  let c := min x (x+w)
  let d := max x (x+w)
  have he : d-c = |w| := by
    rcases le_total 0 w with hp'|hp'
    · simp [d,c,max_eq_right (le_add_of_nonneg_right hp'),
        min_eq_left (le_add_of_nonneg_right hp'),abs_of_nonneg hp']
    have hw' : x+w ≤ x := by linarith
    simp [d,c,max_eq_left hw',min_eq_right hw',abs_of_nonpos hp']
  have hd : c < d := sub_pos.mp (he.symm ▸ abs_pos.mpr (show w ≠ 0 from h₃))
  have hx' : x ∈ Icc c d := left_mem_uIcc
  have H : Lifted U x y c d J r := hs U hu _ _ c d J hx' hj
    ((convex_iff_ordConnected.mp (convex_ball _ _)).uIcc_subset hx h₁)
    hJ ((convex_iff_ordConnected.mp (convex_ball _ _)).uIcc_subset (mem_ball_self hδ) h₂) hb
  obtain ⟨n,hm,hg,_,hf⟩ := hw _ ((show (Icc c d).Nonempty from ⟨x,hx'⟩).image (arc U x y))
  obtain ⟨R,hi,hj',hp',ha⟩ := H.slice (n := n) hC' (hc U hu) (by rw [he]; exact hf)
  obtain ⟨hS,hf'⟩ := hT n R ha
  have hg' : Reaches A (arc U x y '' Icc c d) (d-c) ρ n := by
    unfold Reaches
    rw [abs_of_pos (sub_pos.mpr hd),he]
    exact hg
  exact ⟨n,hm,widen R hr',hS,hi,hj',c,d,hi,he,
    terminal_width hC' hρ hc hS hf' hi.ge (hj'.ge hj) hp' hd hg'⟩

end Flows.Anosov.Relative
