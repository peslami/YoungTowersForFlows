module

public import Flows.Framework.Mixing.HeightWindow

/-! # Height estimates for interval thickening -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Thickening
variable {δ ξ v : ℝ}

/-- Interpolation at the window scale. The
estimate applies to both very short and very long translations. -/
theorem interpolate (hd : 0 < δ) (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (v : ℝ) :
    min δ |v| ≤ δ * (|v| / δ) ^ (2*ξ) := by
  by_cases hv : v = 0
  · simp [hv,hd.le]; positivity
  have hp := div_pos (abs_pos.mpr hv) hd
  rcases le_total |v| δ with h | h
  · rw [min_eq_right h]
    have he := Real.rpow_le_rpow_of_exponent_ge hp ((div_le_one hd).mpr h)
      (show 2*ξ ≤ 1 by linarith)
    rw [Real.rpow_one] at he
    exact (div_le_iff₀' hd).mp he
  · rw [min_eq_left h]
    exact le_mul_of_one_le_right hd.le
      (Real.one_le_rpow ((one_le_div hd).mpr h) (by positivity))

/-- Height norm of the window. The same
constant as in the translation estimate bounds the window. -/
theorem window_height (hd : 0 < δ) (hs : δ ≤ 1) (hx : 0 < ξ) :
    HeightBound (window 0 δ) (2 * Real.sqrt δ * (δ⁻¹)^ξ) := by
  have he : (fun s => window 0 δ s ^ 2) = window 0 δ := by
    funext s
    simp only [window,indicator,Pi.one_apply]
    split <;> norm_num
  have h := window_integral 0 hd.le
  refine ⟨by positivity,he.symm ▸ h.1,?_⟩
  rw [he,h.2,mul_pow,mul_pow,Real.sq_sqrt hd.le]
  have hp := Real.one_le_rpow ((one_le_inv₀ hd).mpr hs) hx.le
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hp) hd.le]

/-- Translation norm of the window. The exponent
can be any positive number at most one half. -/
theorem translation_height (hd : 0 < δ) (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (v : ℝ) :
    HeightBound (fun s => window 0 δ s - window 0 δ (s-v))
      (2 * Real.sqrt δ * (δ⁻¹)^ξ * |v|^ξ) := by
  obtain ⟨hi,he⟩ := window_translation hd v
  refine ⟨by positivity,hi,he.trans ((mul_le_mul_of_nonneg_left
    (interpolate hd hx hx' v) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)⟩
  rw [mul_comm (2:ℝ) ξ,Real.rpow_mul (by positivity),Real.rpow_two,
    div_eq_mul_inv,Real.mul_rpow (abs_nonneg _) (by positivity)]
  simp only [mul_pow,Real.sq_sqrt hd.le]
  ring

end Flows.Framework.Thickening
