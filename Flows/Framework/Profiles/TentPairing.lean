module

public import Flows.Framework.Profiles.ProfileAverage

/-! # Testing height averages on a common bounded interval -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}
open scoped Topology RealInnerProductSpace
local notation "H" => Lp ℝ 2 (volume : Measure ℝ)
variable {g : ℝ → ℝ} {R L : ℝ}

/-- Truncated test.
A bounded measurable test on a finite height interval belongs to L². -/
theorem test_memLp (hg : Measurable g) (hb : ∀ s, |g s| ≤ L) (R : ℝ) :
    MemLp ((Icc (-R) R).indicator g) 2 volume := by
  let S := Icc (-R) R
  have hm := hg.indicator (measurableSet_Icc (a := -R) (b := R))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi : Integrable (S.indicator (fun _ => L^2)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  refine hi.mono' (hm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h : s ∈ Icc (-R) R
  · simpa [S,h] using pow_le_pow_left₀ (abs_nonneg _) (hb s) 2
  simp [S,h]

/-- Pairing with a bounded test.
Truncation leaves the integral unchanged when the first function
vanishes outside the given interval. -/
theorem height_pairing {u : H} (hu : ⇑u =ᵐ[volume] f)
    (hs : ∀ s, R ≤ |s| → f s = 0) (hg : Measurable g) (hb : ∀ s, |g s| ≤ L) :
    ⟪u,(test_memLp hg hb R).toLp _⟫ = ∫ s, f s * g s := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,(test_memLp hg hb R).coeFn_toLp] with s he ht
  rw [Real.inner_apply,he,ht]
  by_cases h : s ∈ Icc (-R) R
  · rw [indicator_of_mem h,mul_comm]
  rw [hs s (le_of_not_gt fun e => h (abs_le.mp e.le)),zero_mul,zero_mul]

/-- Convergence against a bounded test.
All averages have support in the original interval enlarged by one. -/
theorem average_pairing_limit (hf : MemLp f 2 volume) (hs : ∀ s, R ≤ |s| → f s = 0)
    (hg : Measurable g) (hb : ∀ s, |g s| ≤ L) (hq : 0 ≤ Q) :
    Tendsto (fun n => ∫ s, tentAverage (dyadicWidth Q n) f s * g s)
      atTop (𝓝 (∫ s, f s * g s)) := by
  let u := hf.toLp f
  have ht := (dyadic_limit Q u).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := (test_memLp hg hb (R+1)).toLp _))
  rw [height_pairing hf.coeFn_toLp (fun s h => hs s (by linarith)) hg hb] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have he : ⇑(dyadicAverage Q n u) =ᵐ[volume] tentAverage (dyadicWidth Q n) f := by
    rw [← tentAverage_congr hf.coeFn_toLp]
    exact (average_memLp u (show 0 < dyadicWidth Q n by unfold dyadicWidth; positivity)).coeFn_toLp
  apply height_pairing he _ hg hb
  intro s h
  have hr := (width_bounds hq n).2.1.trans (width_bounds hq n).2.2
  exact Profile.average_support hs _ _ (by linarith)

end
end Flows.Framework
