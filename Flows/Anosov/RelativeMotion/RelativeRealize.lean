module

public import Flows.Anosov.RelativeMotion.RelativeRestop

/-! # Passages in the prepared chain -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Box A} {T : Chain A} {n : ℕ}
    {x y r C c d ρ : ℝ} {J : Set ℝ} {hr : r ≤ P.r}

/-- Realization of an expanded arc.
Translate the terminal width from the lifted arc to its coordinate interval. -/
theorem Chain.Prepared.realize (ht : T.Prepared P U (disk U.b (x,y)) hr)
    (hu : U ∈ P.s) (hC : 0 < C)
    (hc : ∀ W ∈ P.s, ∀ p ∈ W.outerBox, Compares A W.b C p)
    (hρ : 0 < ρ) (hd : c < d) (H : Lifted U x y c d J r)
    (hg : Reaches A (arc U x y '' Icc c d) (d-c) ρ n)
    (hf : ∀ p ∈ arc U x y '' Icc c d, |d-c| * A.un n p ≤ r/C) :
    ∃ R : Slice U n P.r, R.Tracks P.s (T.cut n) ∧ R.I = Icc c d ∧ R.J = J ∧
      Reached (P := P) R (T.cut n) c d (ρ/(C^2 * exp P.osc)) := by
  rw [abs_of_pos (sub_pos.mpr hd)] at hf
  obtain ⟨R,hi,hj,he,hp⟩ := H.slice (n := n) hC (hc U hu) hf
  obtain ⟨hS,hf'⟩ := ht n R hp
  exact ⟨widen R hr,hS,hi,hj,terminal_width hC hρ hc hS hf' hi.ge (hj.ge H.second) he hd hg⟩

/-- Arbitrarily long passages.
Shrink the initial unstable displacement in the chosen chain. -/
theorem Parameters.prepared_stops (P : Parameters A) (h : 0 < r) (hr : r ≤ P.r) :
    ∃ δ l : ℝ, 0 < δ ∧ 0 < l ∧ ∀ U ∈ P.s, ∀ x ∈ ball (0:ℝ) U.r,
      ∀ y ∈ ball (0:ℝ) U.r, ∀ T : Chain A, T.Prepared P U (disk U.b (x,y)) hr →
        ∀ J ⊆ ball (0:ℝ) U.r, y ∈ J → J ⊆ ball y δ → Stops P U T x J l := by
  obtain ⟨δ,hδ,hs⟩ := short_rectangles P.s P.nonempty h
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨ρ,hρ,hs'⟩ := stopping A (div_pos h hC')
  refine ⟨δ,ρ/(C^2 * exp P.osc),hδ,by positivity,?_⟩
  intro U hu x hx y hy T ht J hJ hj hb m
  have hn : Tendsto (fun w : ℝ => x+w) (𝓝[≠] 0) (𝓝 x) := by
    have hn : Tendsto (fun w : ℝ => w) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hn.const_add x
  filter_upwards [hs' m,hn (isOpen_ball.mem_nhds hx),hn (ball_mem_nhds x hδ),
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
  obtain ⟨R,hS,hi,hj',ha⟩ := ht.realize (n := n) hu hC' hc hρ hd H
    (by unfold Reaches; rw [abs_of_pos (sub_pos.mpr hd),he]; exact hg)
    (by rw [abs_of_pos (sub_pos.mpr hd),he]; exact hf)
  exact ⟨n,hm,R,hS,hi,hj',c,d,hi,he,ha⟩

end Flows.Anosov.Relative
