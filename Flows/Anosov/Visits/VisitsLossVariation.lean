module

public import Flows.Anosov.Visits.VisitsWeightedFuture

/-! # Variation of the logarithmic cost -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {D C : ℝ} {x y : M}

/-- One-sided cost comparison.
Control the positive logarithm by comparing the improper integrals. -/
theorem loss_le (hD : 0 ≤ D) (hC : 0 ≤ C) (hy : improper A F y ≠ ∞)
    (h : ∀ s, 0 ≤ s → total A F s x - total A F s y ≤ C) :
    loss A F D x - loss A F D y ≤ D*C := by
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) (improper_le h)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at hs
  have hl := (Real.posLog_le_posLog (by have := (@ENNReal.toReal_nonneg (improper A F x)); linarith)
    hs).trans Real.posLog_mul
  rw [Real.posLog_eq_log (x := exp C) (by rw [abs_of_pos (exp_pos _)]; exact Real.one_le_exp_iff.mpr hC),log_exp] at hl
  unfold loss
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hD
  linarith

/-- Cost under time translation.
Apply the shift estimate to the orbit integrals. -/
theorem loss_shift (hF : Continuous F) (hb : ∀ z, |F z| ≤ B) (hD : 0 ≤ D)
    (hx : improper A F x ≠ ∞) {s : ℝ} (hs : |s| ≤ C) :
    loss A F D (A.act s x) - loss A F D x ≤ D*(2*B*C) := by
  have h := (abs_nonneg _).trans (hb x)
  have h' := (abs_nonneg _).trans hs
  refine loss_le hD (by positivity) hx ?_
  intro u _
  exact (le_of_abs_le (shift_bound A hF hb s u x)).trans
    (by linarith [mul_le_mul_of_nonneg_left hs h])

end Flows.Anosov.Visits
