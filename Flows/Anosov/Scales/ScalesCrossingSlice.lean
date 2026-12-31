module

public import Flows.Anosov.RelativeMotion.RelativeRealize

/-! # A slice from an expansion threshold -/

@[expose] public section
open Set Metric Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Crossing slice.
Stop at a uniform positive width while retaining the prescribed stable interval. -/
theorem crossing_slice (P : Parameters A) :
    ∃ σ > 0, ∀ c > 0, ∃ l > 0, ∃ ε > 0, ∀ U ∈ P.s, ∀ a b : ℝ, a < b →
      b-a < ε → Icc a b ⊆ ball (0:ℝ) U.r → ∀ J ⊆ ball (0:ℝ) U.r,
      ∀ y ∈ J, J ⊆ ball y σ → ∀ x ∈ Icc a b, ∀ n : ℕ,
      c ≤ (b-a) * A.un n (disk U.b (x,y)) →
      ∃ k ≤ n, ∃ (S : Itinerary A k) (F : Slice U k P.r), F.Tracks P.s S ∧
        F.I = Icc a b ∧ F.J = J ∧ l ≤ |coord S.f k b - coord S.f k a| := by
  obtain ⟨r,hr,hr',ht⟩ := P.track_lifts
  obtain ⟨σ,hσ,hs⟩ := short_rectangles P.s P.nonempty hr
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hp := zero_lt_one.trans_le hC
  refine ⟨σ,hσ,?_⟩
  intro c h
  obtain ⟨ρ,hρ,hf⟩ := stopping A (lt_min (div_pos hr hp) h)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhdsWithin_iff.mp (hf 0)
  refine ⟨ρ/(C^2*exp P.osc),by positivity,min d σ,lt_min hd hσ,?_⟩
  intro U hu a b hab hw hi J hJ y hy hj x hx n hn
  have hw₀ : b-a ∈ ball (0:ℝ) d := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr hab)]
    exact (lt_min_iff.mp hw).1
  have hi' : Icc a b ⊆ ball x σ := by
    intro u hu
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hu.1,hu.2,hx.1,hx.2,(lt_min_iff.mp hw).2]
  have hh := hs U hu x y a b J hx hy hi hJ hi' hj
  let D := arc U x y '' Icc a b
  have hd₀ : disk U.b (x,y) ∈ D := by
    exact ⟨x,hx,(lifted_arc U x y x).symm.trans (lifted_disk _ _ _)⟩
  obtain ⟨k,_,hg,hk,hb⟩ := @hd' (b-a) ⟨hw₀,(sub_pos.mpr hab).ne'⟩ D ⟨_,hd₀⟩
  have hkn : k ≤ n := by
    by_contra! hlt
    apply hk n hlt
    obtain ⟨q,hq,hq'⟩ := hg
    have hρ' : ρ ≤ c := hq'.trans ((hb q hq).trans (min_le_right _ _))
    exact ⟨_,hd₀,by rw [abs_of_pos (sub_pos.mpr hab)]; exact hρ'.trans hn⟩
  obtain ⟨hstart,hzero⟩ := core_disk (U := U) (hi hx) (hJ hy)
  obtain ⟨T,hT⟩ := ht U hu _ hstart hzero
  have h₀ : T.Prepared P U (disk U.b (x,y)) hr' := hT
  obtain ⟨F,hF,hI,hJ',hL⟩ := h₀.realize hu hp hc hρ hab hh hg
    (fun p h => (hb p h).trans (min_le_left _ _))
  exact ⟨k,hkn,T.cut k,F,hF,hI,hJ',hL.final⟩

end Flows.Anosov.Scales
