module

public import Flows.Anosov.Visits.VisitsAtlasEstimates

/-! # Choosing the stopping time for each short interval -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable {x y b δ k : ℝ}

/-- Terminal width at the stopping time.
Impose one lower width and upper arc length for all initial intervals. -/
theorem stopped_width (P : Parameters A) {r : ℝ} (hr : 0 < r) :
    ∃ ε l : ℝ, 0 < ε ∧ 0 < l ∧
    ∀ U ∈ P.s, ∀ x y b : ℝ, x < b → b-x < ε →
      Icc x b ⊆ ball (0:ℝ) U.r → y ∈ ball (0:ℝ) U.r →
      ∃ (n : ℕ) (B : Slice U n P.r) (S : Itinerary A n) (c : ℝ),
        B.Tracks P.s S ∧ B.I = Icc x b ∧ B.J = Icc y c ∧ y < c ∧
        Icc y c ⊆ ball (0:ℝ) U.r ∧ B.point = lifted U x y ∧
        Reached (P := P) B S x b l ∧ TerminalArc A (arc U x y) (Icc x b) n r ∧
        ∀ u ∈ Icc x b, ((u,y),arcTime U x y u) ∈ U.b.target := by
  obtain ⟨δ,R,C,hδ,hR,hC,h⟩ := tracked_width P hr
  obtain ⟨ρ,hρ,hs⟩ := stopping A hR
  obtain ⟨a,ha,h₀⟩ := Metric.mem_nhdsWithin_iff.mp (hs 0)
  obtain ⟨d,hd,hd'⟩ := short_rectangles P.s P.nonempty zero_lt_one
  let ε := min a (min δ d)
  have he : 0 < ε := lt_min ha (lt_min hδ hd)
  refine ⟨ε,ρ/C,he,div_pos hρ hC,?_⟩
  intro U hU x y b hxb he' hi hy
  obtain ⟨c,hc,hj,hj'⟩ := right_labels hy he
  have hs' : 0 < b-x := sub_pos.mpr hxb
  have hi' : Icc x b ⊆ ball x ε := by
    intro z hz
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact (sub_le_sub hz.2 (le_refl x) |>.trans_lt he')
  have hx := left_mem_Icc.mpr hxb.le
  have hy' := left_mem_Icc.mpr hc.le
  have hb : b-x ∈ ball (0:ℝ) a := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs']
    exact he'.trans_le (min_le_left _ _)
  obtain ⟨n,_,hg,_,hf⟩ := h₀ ⟨hb,hs'.ne'⟩ _
    ((show (Icc x b).Nonempty from ⟨x,hx⟩).image (arc U x y))
  rw [abs_of_pos hs'] at hf
  have hu : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨B,S,hT,hI,hJ,hB,_,hL,hγ⟩ := h U hU x y x b _ hx hy' hi hj
    (hi'.trans (ball_subset_ball hu)) (hj'.trans (ball_subset_ball hu)) hxb n ρ hρ hg hf
  have hv : ε ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have H := hd' U hU x y x b _ hx hy' hi hj (hi'.trans (ball_subset_ball hv))
    (hj'.trans (ball_subset_ball hv))
  exact ⟨n,B,S,c,hT,hI,hJ,hc,hj,hB,hL,hγ,
    fun u hu => U.outer (H.fits u hu u hu y hy' y hy').1.1⟩

end Flows.Anosov.Visits
