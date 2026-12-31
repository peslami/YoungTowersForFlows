module

public import Flows.Anosov.Visits.VisitsDoubled

/-! # Square integral of the comparison factor -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {ρ C D τ : ℝ}

/-- Exponential cost.
Exponentiate the terminal loss at the chosen scale. -/
def expense (A : Flow M) (F : M → ℝ) (D ρ : ℝ) (x : M) := exp (ρ * loss A F D x)

/-- Square integrability of the cost.
Use the given fractional power bound at twice the exponent. -/
theorem loss_square (A : Flow M) (hF : Continuous F) (hm : μ univ = 1)
    (ht : (2*ρ)*D ≤ τ) (hC : 0 ≤ C)
    (hi : (∫⁻ x, (improper A F x)^τ ∂μ) ≤ ENNReal.ofReal C) :
    MemLp (expense A F D ρ) 2 μ ∧
    (∫ x, (expense A F D ρ x)^2 ∂μ) ≤ exp τ * (1+C) := by
  have he : Measurable (expense A F D ρ) :=
    (measurable_const.mul (loss_measurable A hF D)).exp
  have hs : (∫⁻ x, ENNReal.ofReal ((expense A F D ρ x)^2) ∂μ) ≤
      ENNReal.ofReal (exp τ * (1+C)) := by
    have hx (x : M) : (expense A F D ρ x)^2 = exp (2*ρ * loss A F D x) := by
      rw [expense,sq,← exp_add,← two_mul,← mul_assoc]
    simp_rw [hx]
    rw [ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_add zero_le_one hC,ENNReal.ofReal_one]
    exact loss_integral A hm ht hi
  have hn : 0 ≤ᵐ[μ] fun x => (expense A F D ρ x)^2 := ae_of_all _ fun _ => sq_nonneg _
  have hm' := (he.pow_const 2).aestronglyMeasurable (μ := μ)
  constructor
  · exact (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr
      ⟨hm',(hasFiniteIntegral_iff_ofReal hn).mpr (hs.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Flows.Anosov.Visits
