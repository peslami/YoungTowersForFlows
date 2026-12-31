module

public import Flows.Framework.Profiles.HeightContinuity

/-! # Convergence of the triangular averages in L² -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}
open scoped Topology RealInnerProductSpace
local notation "H" => Lp ℝ 2 (volume : Measure ℝ)

/-- Measurable average.
Integrate the joint Borel function in the translation variable. -/
theorem measurable_average (hm : Measurable f) (r : ℝ) : Measurable (tentAverage r f) := by
  have h : Measurable (fun p : ℝ × ℝ => tent r (p.1-p.2) * f p.2) :=
    ((continuous_tent r).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Square integrability of the average.
Use the height contraction with the norm of the original function. -/
theorem average_memLp (u : H) (hr : 0 < r) : MemLp (tentAverage r u) 2 volume := by
  have hm := (Lp.stronglyMeasurable u).measurable
  have hu : HeightBound u ‖u‖ :=
    ⟨norm_nonneg _,(Lp.memLp u).integrable_sq,(height_norm_sq u).le⟩
  exact (memLp_two_iff_integrable_sq (measurable_average hm r).aestronglyMeasurable).mpr
    (hu.average hm hr).2.1

/-- Dyadic average in L².
The average is taken on a measurable representative. -/
def dyadicAverage (Q : ℝ) (n : ℕ) (u : H) : H :=
  (average_memLp u (show 0 < dyadicWidth Q n by unfold dyadicWidth; positivity)).toLp _

/-- Shrinking width. Any fixed initial scale works. -/
theorem width_limit (Q : ℝ) : Tendsto (dyadicWidth Q) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  unfold dyadicWidth
  simpa only [zero_mul] using h.mul_const (Real.exp (-Q))

/-- Convergence in L².
For sufficiently small widths all translations in the kernel
support have small norm difference from the original function. -/
theorem dyadic_limit (Q : ℝ) (u : H) :
    Tendsto (fun n => dyadicAverage Q n u) atTop (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (small_translations u (half_pos he))
  filter_upwards [(width_limit Q).eventually (gt_mem_nhds hδ)] with n hn
  have hr : 0 < dyadicWidth Q n := by unfold dyadicWidth; positivity
  have hw := tent_error ((Lp.memLp u).locallyIntegrable (by norm_num))
    (Lp.stronglyMeasurable u).measurable hr (K := ε/2)
    (fun v hv => hd (by simpa [Metric.mem_ball,Real.dist_eq] using hv.trans hn))
  let w := dyadicAverage Q n u
  have ha : (fun s => (w-u : H) s ^ 2) =ᵐ[volume]
      fun s => (tentAverage (dyadicWidth Q n) u s - u s)^2 := by
    filter_upwards [Lp.coeFn_sub w u,(average_memLp u hr).coeFn_toLp] with s hs h
    exact congrArg (· ^ 2) (hs.trans (congrArg (· - u s) h))
  have hq := hw.2.2
  rw [← integral_congr_ae ha,height_norm_sq] at hq
  change dist w u < ε
  rw [dist_eq_norm]
  nlinarith

/-- Independence of representative.
Changing the height function on a null set leaves the convolution
unchanged at every evaluation height. -/
theorem tentAverage_congr {g : ℝ → ℝ} (h : f =ᵐ[volume] g) (r : ℝ) :
    tentAverage r f = tentAverage r g := by
  funext s
  exact integral_congr_ae (h.mono fun t ht => congrArg (tent r (s-t) * ·) ht)

/-- Identification of the finite sum.
For any representative the pointwise finite sum represents the
dyadic average in L², hence converges in that space. -/
theorem split_representative (hf : MemLp f 2 volume) (Q : ℝ) (n : ℕ) :
    ⇑(dyadicAverage Q n (hf.toLp f)) =ᵐ[volume]
      fun s => ∑ i ∈ Finset.range (n+1), heightOutput Q i (heightInput Q i f) s := by
  simp_rw [split_L2 hf]
  rw [← tentAverage_congr hf.coeFn_toLp]
  exact (average_memLp (hf.toLp f) (show 0 < dyadicWidth Q n by
    unfold dyadicWidth; positivity)).coeFn_toLp

end
end Flows.Framework
