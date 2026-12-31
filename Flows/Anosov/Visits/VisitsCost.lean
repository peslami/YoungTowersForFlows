module

public import Flows.Anosov.Visits.VisitsInterval
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! # The logarithmic comparison cost -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {ρ C D τ : ℝ}

/-- Logarithmic loss.
Use the positive logarithm of the finite improper integral. -/
def loss (A : Flow M) (F : M → ℝ) (D : ℝ) (x : M) :=
  D * (1 + log⁺ (improper A F x).toReal)

/-- Exponential of the loss.
Compare with a fractional power of the improper integral. -/
theorem exp_loss (z : ℝ≥0∞) (ht : ρ*D ≤ τ) :
    ENNReal.ofReal (exp (ρ*(D*(1+log⁺ z.toReal)))) ≤
      ENNReal.ofReal (exp (ρ*D)) * (1 + z^τ) := by
  rw [← mul_assoc,mul_add,mul_one,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  apply mul_le_mul_right
  rcases le_total z.toReal 1 with h|h
  · rw [(posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg ENNReal.toReal_nonneg]),
      mul_zero,exp_zero,ENNReal.ofReal_one]
    exact le_self_add
  have hf : z ≠ ∞ := by
    intro he
    norm_num [he] at h
  refine le_trans ?_ (le_add_self (b := 1) (a := z^τ))
  have hx := zero_lt_one.trans_le h
  rw [posLog_eq_log (by rwa [abs_of_nonneg ENNReal.toReal_nonneg])]
  refine (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ht (log_nonneg h)))).trans_eq ?_
  rw [← power_factor,exp_log hx,ENNReal.ofReal_toReal hf]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Measurability of the loss.
Use the positive logarithm and the Borel integral formula. -/
theorem loss_measurable (A : Flow M) (hF : Continuous F) (D : ℝ) : Measurable (loss A F D) :=
  measurable_const.mul (measurable_const.add
    (continuous_posLog.measurable.comp (improper_measurable A hF).ennreal_toReal))

omit [BorelSpace M] in
/-- Integral of the exponential cost.
Use the unit mass of the terminal measure. -/
theorem loss_integral (A : Flow M) (hm : μ univ = 1)
    (ht : ρ*D ≤ τ)
    (hi : (∫⁻ x, (improper A F x)^τ ∂μ) ≤ ENNReal.ofReal C) :
    (∫⁻ x, ENNReal.ofReal (exp (ρ*loss A F D x)) ∂μ) ≤
      ENNReal.ofReal (exp τ) * (1 + ENNReal.ofReal C) := by
  refine (lintegral_mono (fun x => exp_loss (improper A F x) ht)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
    lintegral_const,one_mul,hm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ht)) (add_le_add_right hi _)


end Flows.Anosov.Visits
