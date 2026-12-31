module

public import Flows.Anosov.Passages.PassageLabels
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith

/-! # Time integrals on nearby orbit segments -/

@[expose] public section
open Set MeasureTheory Real intervalIntegral
noncomputable section
namespace Flows.Anosov.Passage
variable {f g : ℝ → ℝ} {T s B C ν : ℝ}

/-- Shift of an integration interval.
Bound the two endpoint errors by the uniform bound times the shift. -/
theorem translate (hg : Continuous g) (hb : ∀ t, |g t| ≤ B) (T s : ℝ) :
    |(∫ t in (0:ℝ)..T, g (t+s)) - (∫ t in (0:ℝ)..T, g t)| ≤ 2 * B * |s| := by
  have h (a : ℝ) : ‖∫ t in a+s..a, g t‖ ≤ B * |s| := by
    refine (norm_integral_le_of_norm_le_const (fun t _ =>
      (Real.norm_eq_abs _).trans_le (hb t))).trans_eq ?_
    rw [show a-(a+s) = -s by ring,abs_neg]
  rw [← Real.norm_eq_abs,integral_comp_add_right,integral_interval_sub_interval_comm
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  refine (norm_sub_le _ _).trans ?_
  linarith only [h 0,h T]

/-- One exponential tail.
Integrate the exponential explicitly. -/
theorem one_tail (hν : 0 < ν) (T : ℝ) :
    (∫ t in (0:ℝ)..T, exp (-ν*t)) ≤ ν⁻¹ := by
  rw [integral_comp_mul_left exp (neg_ne_zero.mpr hν.ne'),integral_exp,mul_zero,exp_zero,
    smul_eq_mul,inv_neg,neg_mul,← mul_neg,neg_sub]
  exact mul_le_of_le_one_right (inv_pos.mpr hν).le (sub_le_self _ (exp_pos _).le)

/-- Uniform tail estimates.
Treat the two choices of time direction. -/
theorem tails (hν : 0 < ν) {k : ℝ → ℝ} (hk : k = id ∨ k = fun t => T-t) :
    (∫ t in (0:ℝ)..T, exp (-ν*k t)) ≤ ν⁻¹ := by
  rcases hk with rfl|rfl
  · exact one_tail hν T
  rw [integral_comp_sub_left (fun t => exp (-ν*t)) T,sub_self,sub_zero]
  exact one_tail hν T

/-- Comparison with a time shift.
Combine the endpoint error with the integral of the pointwise exponential estimate. -/
theorem difference (hf : Continuous f) (hg : Continuous g) (hb : ∀ t, |g t| ≤ B)
    (hC : 0 ≤ C) (hν : 0 < ν) (hT : 0 ≤ T)
    {k : ℝ → ℝ} (hk : k = id ∨ k = fun t => T-t)
    (h : ∀ t ∈ Icc 0 T, |f t - g (t+s)| ≤ C * exp (-ν*k t)) :
    |(∫ t in (0:ℝ)..T, f t) - (∫ t in (0:ℝ)..T, g t)| ≤ C * ν⁻¹ + 2 * B * |s| := by
  have hu : Continuous (fun t => g (t+s)) := hg.comp (continuous_id.add continuous_const)
  have hc : Continuous k := by rcases hk with rfl|rfl <;> fun_prop
  refine (abs_sub_le _ (∫ t in (0:ℝ)..T, g (t+s)) _).trans
    (add_le_add ?_ (translate hg hb T s))
  rw [← integral_sub (hf.intervalIntegrable _ _) (hu.intervalIntegrable _ _),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
  have hi : Continuous (fun t => C * exp (-ν*k t)) := by fun_prop
  refine le_trans (integral_mono_on hT ((hf.sub hu).norm.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _) (fun t ht => (Real.norm_eq_abs _).trans_le (h t ht))) ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (tails hν hk) hC

end Flows.Anosov.Passage
