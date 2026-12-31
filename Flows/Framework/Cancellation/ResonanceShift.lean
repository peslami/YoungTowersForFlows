module

public import Flows.Framework.Cancellation.ResonanceBounds

/-! # Translation by a full period

The interior cosine is unchanged. The entire translation error
lies in two intervals whose lengths are proportional to the width,
including when the intervals overlap. -/

@[expose] public section
open MeasureTheory Real Set Function
noncomputable section
namespace Flows.Framework.Resonance
variable {r c s Q : ℝ} {j : ℕ}

/-- Endpoint intervals.
Keep the points at distance at most four widths from either end. -/
def endpointIntervals (r : ℝ) :=
  Icc (-1/2-4*r) (-1/2+4*r) ∪ Icc (1/2-4*r) (1/2+4*r)

/-- Length of the endpoint intervals.
The sum of the lengths is an upper bound even for large widths. -/
theorem endpoint_length (hr : 0 < r) : volume.real (endpointIntervals r) ≤ 16*r := by
  unfold endpointIntervals
  refine (measureReal_union_le _ _).trans ?_
  rw [Real.volume_real_Icc,Real.volume_real_Icc,max_eq_left (by linarith),
    max_eq_left (by linarith)]
  linarith

/-- Exterior of the smoothed interval.
The tent sees no nonzero values of the input. -/
theorem truncated_average_zero (hs : 1/2+r < |s|) (c : ℝ) :
    tentAverage r (truncated r c) s = 0 := by
  rw [tent_translations]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change tent r z * truncated r c (s-z) = (0 : ℝ)
  rcases le_or_gt r |z| with h | h
  · rw [tent_zero h,zero_mul]
  have he : s-z ∉ Icc (-(1:ℝ)/2) (1/2) := by
    intro hh
    have hu : |s-z| ≤ 1/2 := abs_le.mpr (by simpa only [neg_div,mem_Icc] using hh)
    have ht := abs_add_le (s-z) z
    rw [sub_add_cancel] at ht
    linarith
  rw [truncated,indicator_of_notMem he,mul_zero]

/-- Exterior of the output.
Both terms of the output vanish outside the enlarged interval. -/
theorem output_outside (hs : 1/2+2*dyadicWidth Q j < |s|) (c : ℝ) :
    resonantOutput Q j c s = 0 := by
  have hr : 0 < dyadicWidth Q j := by unfold dyadicWidth; positivity
  have ht := abs_add_le (s-dyadicWidth Q j) (dyadicWidth Q j)
  rw [sub_add_cancel,abs_of_pos hr] at ht
  simp only [resonantOutput,heightOutput,truncated_average_zero
    (by linarith : 1/2+dyadicWidth Q j < |s|),truncated_average_zero
    (by linarith : 1/2+dyadicWidth Q j < |s-dyadicWidth Q j|),ite_self,sub_zero]

/-- Support of the translation error.
Away from the endpoint intervals both values lie in the
cosine region or both vanish. -/
theorem output_period (hj : j ≠ 0) (hs : s ∉ endpointIntervals (dyadicWidth Q j)) (c : ℝ) :
    resonantOutput Q j c (s-2*dyadicWidth Q j) = resonantOutput Q j c s := by
  let r := dyadicWidth Q j
  have hr : 0 < r := by unfold r dyadicWidth; positivity
  have ht := abs_sub s (2*r)
  rw [abs_of_pos (by positivity : 0 < 2*r)] at ht
  by_cases h : |s| ≤ 1/2-4*r
  · have ha : |s-2*r| + 2*r ≤ 1/2 := by linarith
    have hb : |s| + 2*r ≤ 1/2 := by linarith
    unfold resonantOutput
    rw [output_inside Q hj c ha,output_inside Q hj c hb,
      show s-2*r = s-r-r by ring,half_period hr,half_period hr,neg_neg]
  have ho : 1/2 + 4*r < |s| := by
    by_contra! hn
    apply hs
    change s ∈ endpointIntervals r
    rw [endpointIntervals,mem_union,mem_Icc,mem_Icc]
    rcases le_total s 0 with he | he
    · rw [abs_of_nonpos he] at hn h
      left
      constructor <;> linarith
    rw [abs_of_nonneg he] at hn h
    right
    constructor <;> linarith
  have hu := abs_add_le (s-2*r) (2*r)
  rw [sub_add_cancel,abs_of_pos (by positivity : 0 < 2*r)] at hu
  rw [output_outside (by linarith : 1/2+2*r < |s-2*r|),
    output_outside (by linarith : 1/2+2*r < |s|)]

/-- Smoothed amplitude.
The nonnegative tent has mass one. -/
theorem truncated_average_bound (hr : 0 < r) (hc : 0 < c) (s : ℝ) :
    |tentAverage r (truncated r c) s| ≤ c := by
  have he : (∫ z, tent r z * c) = c := by rw [integral_mul_const,tent_area hr,one_mul]
  rw [tent_translations,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le ((tent_integrable r).mul_const c) ?_) he.le
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tent_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (truncated_bound hc _ _) (tent_nonneg _ _)

/-- Output amplitude.
The two terms of the output are bounded by the same amplitude. -/
theorem resonant_bound (hj : j ≠ 0) (hc : 0 < c) (Q s : ℝ) :
    |resonantOutput Q j c s| ≤ 2*c := by
  have hr : 0 < dyadicWidth Q j := by unfold dyadicWidth; positivity
  simp only [resonantOutput,heightOutput,ite_eq_right hj,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (truncated_average_bound hr hc _) (truncated_average_bound hr hc _))

/-- Error after one period.
The pointwise bound on the difference is four times the
amplitude. Its height norm gains the square root of the width. -/
theorem period_error (hj : j ≠ 0) (hc : 0 < c) (Q : ℝ) :
    let r := dyadicWidth Q j
    let h := resonantOutput Q j c
    heightSize (fun s => h (s-2*r) - h s) ≤ 16*c*sqrt r := by
  intro r h
  have hr : 0 < r := by unfold r dyadicWidth; positivity
  have hv : MemLp h 2 volume := output_integrable hc Q j
  have hm := hv.comp_measurePreserving (measurePreserving_sub_right volume (2*r))
  have hs : support ((h ∘ (· - 2*r)) - h) ⊆ endpointIntervals r := by
    intro s h'
    by_contra hn
    exact h' (sub_eq_zero.mpr (output_period hj hn c))
  have hb (s : ℝ) : |((h ∘ (· - 2*r)) - h) s| ≤ 4*c := by
    refine (abs_sub (h (s-2*r)) (h s)).trans ?_
    rw [show 4*c = 2*c+2*c by ring]
    exact add_le_add (resonant_bound hj hc Q _) (resonant_bound hj hc Q _)
  have he := square_on_support (hm.sub hv) (measurableSet_Icc.union measurableSet_Icc)
    (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne hs hb
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,he.trans ((mul_le_mul_of_nonneg_right (endpoint_length hr)
    (sq_nonneg _)).trans ?_)⟩
  rw [mul_pow (16*c),sq_sqrt hr.le]
  exact le_of_eq (by ring)

end Flows.Framework.Resonance
