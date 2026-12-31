module

public import Flows.Anosov.RelativeMotion.RelativeTerminalCore

/-! # Stopping inside a terminal disk -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Interior stopping.
Retain both terminal intervals inside the disk and a positive terminal width. -/
theorem Parameters.inner_stop (P : Parameters A) :
    ∃ ε l : ℝ, 0 < ε ∧ 0 < l ∧ ∀ U ∈ P.s, ∀ a b c d : ℝ, a < b → c < d →
      b-a < ε → d-c < ε → Icc a b ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      ∃ n : ℕ, ∃ (S : Itinerary A n) (R : Slice U n P.r), R.Tracks P.s S ∧
        R.I = Icc a b ∧ R.J = Icc c d ∧ l ≤ |coord S.f n b - coord S.f n a| ∧
        coord S.f n '' Icc a b ⊆ ball (0:ℝ) (S.W n).r ∧
        coord S.g n '' Icc c d ⊆ ball (0:ℝ) (S.W n).r := by
  obtain ⟨r,hr,hr',ht⟩ := P.inner_tracks
  obtain ⟨σ,hσ,hs⟩ := short_rectangles P.s P.nonempty hr
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hp := zero_lt_one.trans_le hC
  obtain ⟨ρ,hρ,hf⟩ := stopping A (div_pos hr hp)
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhdsWithin_iff.mp (hf 0)
  refine ⟨min η σ,ρ/(C^2*exp P.osc),lt_min hη hσ,by positivity,?_⟩
  intro U hu a b c d hab hcd hi hj hI hJ
  have hi' : b-a ∈ ball (0:ℝ) η := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr hab)]
    exact (lt_min_iff.mp hi).1
  have hsub {x y : ℝ} (h : y-x < min η σ) : Icc x y ⊆ ball x σ := by
    intro t ht
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2,(lt_min_iff.mp h).2]
  have hx := left_mem_Icc.mpr hab.le
  have hy := left_mem_Icc.mpr hcd.le
  have H := hs U hu a c a b (Icc c d) hx hy hI hJ (hsub hi) (hsub hj)
  obtain ⟨n,hn,hg,_,hb⟩ := @hη' (b-a) ⟨hi',(sub_pos.mpr hab).ne'⟩
    _ ((show (Icc a b).Nonempty from ⟨_,hx⟩).image (arc U a c))
  rw [abs_of_pos (sub_pos.mpr hab)] at hb
  obtain ⟨R,hi,hj,he,he'⟩ := H.slice hp (hc U hu) hb
  obtain ⟨S,hS,hf',h₁,h₂⟩ := ht U hu n hn R
    (by rw [he']; exact (core_disk (U := U) (hI hx) (hJ hy)).2)
  have hw := terminal_width hp hρ hc hS hf' hi.ge (hj.ge hy) he hab hg
  rw [hi] at h₁
  rw [hj] at h₂
  exact ⟨n,S,widen R hr',hS,hi,hj,hw.final,h₁,h₂⟩

end Flows.Anosov.Relative
