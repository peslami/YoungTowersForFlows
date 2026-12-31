module

public import Flows.Framework.Mixing.WindowNorm

/-! # Normalized height kernels for plaque observations -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Thickening
variable {δ ξ v : ℝ}

/-- Height kernel. Nonnegativity and
normalization are used to remove the thickening. -/
structure Kernel (k : ℝ → ℝ) (δ ξ K : ℝ) : Prop where
  measurable : Measurable k
  nonneg : ∀ s, 0 ≤ k s
  support : ∀ s, δ < |s| → k s = 0
  integral : Integrable k
  mass : (∫ s, k s) = 1
  height : HeightBound k K
  translate : ∀ v, |v| ≤ 1 → HeightBound (fun s => k s - k (s-v)) (K * |v|^ξ)

/-- Normalized interval. Use the full
width of the interval as the divisor. -/
noncomputable def interval (δ s : ℝ) := (2*δ)⁻¹ * window 0 δ s

/-- Scaling identity. Normalization changes
the square root of the radius into its reciprocal. -/
theorem interval_factor (hd : 0 < δ) (ξ : ℝ) :
    |(2*δ)⁻¹| * (2 * Real.sqrt δ * (δ⁻¹)^ξ) = δ ^ (-(1/2:ℝ)-ξ) := by
  rw [abs_of_pos (by positivity),sub_eq_add_neg,Real.rpow_add hd,
    Real.rpow_neg hd.le,Real.rpow_neg hd.le,Real.inv_rpow hd.le,← Real.sqrt_eq_rpow]
  have hp := Real.sqrt_pos.mpr hd
  have he := Real.sq_sqrt hd.le
  field_simp
  nlinarith

/-- Interval kernel. The normalized indicator
has height and translation bounds with the sharp scale exponent. -/
theorem interval_kernel (hd : 0 < δ) (hs : δ ≤ 1) (hx : 0 < ξ) (hx' : ξ ≤ 1/2) :
    Kernel (interval δ) δ ξ (δ ^ (-(1/2:ℝ)-ξ)) where
  measurable := measurable_const.mul (measurable_const.indicator measurableSet_Icc)
  nonneg s := by
    unfold interval window
    simp only [indicator,Pi.one_apply]
    split <;> positivity
  support s h := by
    have he : s ∉ Icc (0-δ) (0+δ) := by simpa [mem_Icc,← abs_le] using not_le.mpr h
    rw [interval,window,indicator_of_notMem he,mul_zero]
  integral := (window_integral 0 hd.le).1.const_mul _
  mass := by
    unfold interval
    rw [integral_const_mul,(window_integral 0 hd.le).2,inv_mul_cancel₀ (by positivity)]
  height := (window_height hd hs hx).scale (interval_factor hd ξ).le
  translate v _ := by
    simp only [interval,← mul_sub]
    apply (translation_height hd hx hx' v).scale
    rw [← mul_assoc,interval_factor hd]

end Flows.Framework.Thickening
