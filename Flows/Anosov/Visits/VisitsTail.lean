module

public import Flows.Anosov.Visits.VisitsDuration

/-! # Exponential bounds for the deficit -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {χ : M → ℝ} {a ε ρ C c : ℝ}

/-- Weight integral.
Sum the given exponential estimates over integer times. -/
theorem Visit.weight_integral (h : Visit χ) (A : Flow M)
    (ha : 0 ≤ a) (hr : 0 < ρ) (hC : 0 ≤ C) (hc : 0 < c)
    (he : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (future A (fun y => 2*a-χ y) ρ n x) ∂μ) ≤
      ENNReal.ofReal (C*exp (-c*n))) :
    (∫⁻ x, weight A χ a ρ x ∂μ) ≤
      ENNReal.ofReal (exp (ρ*a) * (∑' n : ℕ, C*exp (-c*n))) := by
  have hm (n : ℕ) :
      Measurable (fun x => ENNReal.ofReal (future A (fun y => 2*a-χ y) ρ n x)) := by
    simp only [future,h.shifted]
    exact (measurable_const.mul (measurable_const.sub
      (h.total_measurable A (Nat.cast_nonneg _)))).exp.ennreal_ofReal
  have hs : Summable (fun n : ℕ => C*exp (-c*n)) := by
    simpa only [mul_comm (-c)] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)).mul_left C
  refine (lintegral_mono (h.weight_series A ha hr)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum (fun n => (hm n).aemeasurable),ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (exp_pos _).le) hs]
  exact mul_le_mul_right (tsum_le_tsum he) _

/-- Tail bound.
Include infinite deficits in every upper tail. -/
theorem Visit.tail (h : Visit χ) (A : Flow M) (hr : 0 < ρ) (hC : 0 ≤ C)
    (hi : (∫⁻ x, weight A χ a ρ x ∂μ) ≤ ENNReal.ofReal C) :
    (∀ᵐ x ∂μ, deficit A χ a x ≠ ∞) ∧
      ∀ R : ℝ, μ {x | ENNReal.ofReal R < deficit A χ a x} ≤
        ENNReal.ofReal (C*exp (-ρ*R)) := by
  have hm := h.weight_measurable A a ρ
  constructor
  · filter_upwards [ae_lt_top hm (hi.trans_lt ENNReal.ofReal_lt_top).ne] with x hx he
    simp [weight,he] at hx
  intro R
  have hs : {x | ENNReal.ofReal R < deficit A χ a x} ⊆
      {x | ENNReal.ofReal (exp (ρ*R)) ≤ weight A χ a ρ x} := by
    intro x hx
    by_cases hh : deficit A χ a x = ∞
    · simp [weight,hh]
    simp only [mem_ofPred_eq,weight,hh,ite_false]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_iff_le_toReal hh).mp (le_of_lt hx)) hr.le))
  have hu := (mul_meas_ge_le_lintegral hm (ENNReal.ofReal (exp (ρ*R)))).trans hi
  have ht := mul_le_mul_right hu (ENNReal.ofReal (exp (-ρ*R)))
  rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_mul,neg_add_cancel,
    exp_zero,ENNReal.ofReal_one,one_mul,mul_comm _ (ENNReal.ofReal C),
    ← ENNReal.ofReal_mul hC] at ht
  rw [neg_mul]
  exact (measure_mono hs).trans ht


end Flows.Anosov.Visits
