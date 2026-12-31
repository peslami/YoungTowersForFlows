module

public import Flows.Anosov.Visits.VisitsImproper

/-! # Integrability of fractional powers -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {ρ C c : ℝ}

/-- Pointwise fractional bound.
Apply subadditivity to the series of exponential terms. -/
theorem improper_power (A : Flow M) (hF : Continuous F)
    (hf : ∀ x, |F x| ≤ B) (hb : 0 ≤ B) (hr : ρ ∈ Ioc (0:ℝ) 1) (x : M) :
    (improper A F x)^ρ ≤ ENNReal.ofReal (exp (ρ*B)) *
      ∑' n : ℕ, ENNReal.ofReal (future A F ρ n x) := by
  refine (ENNReal.rpow_le_rpow (improper_series A hF hf hb x).2 hr.1.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.1.le,power_factor]
  refine mul_le_mul_right ?_ _
  exact (power_sum _ hr).trans_eq (tsum_congr fun _ => power_factor _)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Measurability of the improper integral.
Integrate the measurable exponential over time. -/
theorem improper_measurable (A : Flow M) (hF : Continuous F) : Measurable (improper A F) := by
  have h : Continuous (fun z : M × ℝ => total A F z.2 z.1) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z t => F (A.act t z.1))
      (hF.comp (A.joint.comp (continuous_snd.prodMk (continuous_fst.fst)))) continuous_snd
  exact h.rexp.measurable.ennreal_ofReal.lintegral_prod_right'

/-- Integrated power bound.
Sum the exponential estimates over integer times. -/
theorem improper_integral (A : Flow M) (hF : Continuous F) (hf : ∀ x, |F x| ≤ B)
    (hb : 0 ≤ B) (hr : ρ ∈ Ioc (0:ℝ) 1) (hc : 0 < c) (hC : 0 ≤ C)
    (he : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (future A F ρ n x) ∂μ) ≤
      ENNReal.ofReal (C*exp (-c*n))) :
    (∫⁻ x, (improper A F x)^ρ ∂μ) ≤
      ENNReal.ofReal (exp (ρ*B) * (∑' n : ℕ, C*exp (-c*n))) := by
  have hm (n : ℕ) : Measurable (fun x => ENNReal.ofReal (future A F ρ n x)) :=
    (continuous_const.mul (total_continuous A hF n)).rexp.measurable.ennreal_ofReal
  have hs : Summable (fun n : ℕ => C*exp (-c*n)) := by
    simpa only [mul_comm (-c)] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)).mul_left C
  refine (lintegral_mono (improper_power A hF hf hb hr)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum (fun n => (hm n).aemeasurable),ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (exp_pos _).le) hs]
  exact mul_le_mul_right (tsum_le_tsum he) _


end Flows.Anosov.Visits
