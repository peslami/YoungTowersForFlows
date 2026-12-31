module

public import Flows.Anosov.Visits.VisitsArcCover
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Fractional powers of exponential series -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

/-- Fractional subadditivity.
Allow an infinite sum of extended nonnegative terms. -/
theorem power_sum (f : ℕ → ℝ≥0∞) {ρ : ℝ} (hr : ρ ∈ Ioc (0:ℝ) 1) :
    (∑' n, f n)^ρ ≤ ∑' n, (f n)^ρ := by
  have hf (n : ℕ) : (∑ i ∈ Finset.range n, f i)^ρ ≤ ∑ i ∈ Finset.range n, (f i)^ρ := by
    induction n with
    | zero => simp [ENNReal.zero_rpow_of_pos hr.1]
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr.1.le hr.2).trans (add_le_add_left ih _)
  apply (ENNReal.le_rpow_inv_iff hr.1).mp
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  apply (ENNReal.le_rpow_inv_iff hr.1).mpr
  exact (hf n).trans (sum_le_tsum _)

/-- Power of an exponential.
Rescale the exponent before taking the extended value. -/
theorem power_factor {ρ : ℝ} (x : ℝ) :
    ENNReal.ofReal (exp x)^ρ = ENNReal.ofReal (exp (ρ*x)) := by
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos x),← exp_mul,mul_comm]


end Flows.Anosov.Visits
