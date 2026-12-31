module

public import Flows.Anosov.Visits.VisitsLossSquare

/-! # Separating the comparison cost from future visits -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {ρ C D τ u : ℝ} {G : M → ℝ} {H : ℝ}

/-- Square of the future factor.
Express the square integral by doubling the exponent. -/
theorem future_square (A : Flow M) (hG : Measurable G) (hb : ∀ x, |G x| ≤ H)
    (ρ : ℝ) (hu : 0 ≤ u) :
    MemLp (future A G ρ u) 2 μ ∧
    (∫ x, (future A G ρ u x)^2 ∂μ) = moment A μ G (2*ρ) u := by
  have hm : Measurable (future A G ρ u) := (measurable_const.mul (borel_total hG A hu)).exp
  have he (x : M) : (future A G ρ u x)^2 = exp (2*ρ * total A G u x) := by
    rw [future,sq,← exp_add,← two_mul,← mul_assoc]
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp_rw [he]
  exact ⟨borel_exp A hG hb _ hu,rfl⟩

/-- Weighted future integral.
Use the two square integral estimates in the Cauchy–Schwarz inequality. -/
theorem weighted_future (A : Flow M) (hF : Continuous F) (hm : μ univ = 1)
    (ht : (2*ρ)*D ≤ τ) (hC : 0 ≤ C)
    (hi : (∫⁻ x, (improper A F x)^τ ∂μ) ≤ ENNReal.ofReal C)
    (hG : Measurable G) (hb : ∀ x, |G x| ≤ H) (hu : 0 ≤ u) :
    Integrable (fun x => expense A F D ρ x * future A G ρ u x) μ ∧
      (∫ x, expense A F D ρ x * future A G ρ u x ∂μ) ≤
        √(exp τ * (1+C)) * √(moment A μ G (2*ρ) u) := by
  obtain ⟨hf,hs⟩ := loss_square A hF hm ht hC hi
  obtain ⟨hg,he⟩ := future_square (μ := μ) A hG hb ρ hu
  refine ⟨hf.integrable_mul hg,?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := expense A F D ρ) (g := future A G ρ u) (μ := μ)
    (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ fun _ => (exp_pos _).le)
    (by simpa using hf) (by simpa using hg)
  simp_rw [Real.rpow_two,← Real.sqrt_eq_rpow,he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))

end Flows.Anosov.Visits
