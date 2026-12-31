module

public import Flows.Anosov.Visits.VisitsExpenseVariation

/-! # Splitting the exponential integral for a Borel function -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {ρ t u : ℝ}

/-- Time translation for Borel observables.
Use boundedness and additivity to split the integral at the joining point. -/
theorem split_borel (hm : ∀ s, MeasurePreserving (A.act s) μ μ)
    (hF : Measurable F) (hb : ∀ x, |F x| ≤ B)
    (ρ : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Integrable (past A F ρ t) μ ∧
    Integrable (fun x => past A F ρ t x * future A F ρ u x) μ ∧
    moment A μ F ρ t = (∫ x, past A F ρ t x ∂μ) ∧
    moment A μ F ρ (t+u) = ∫ x, past A F ρ t x * future A F ρ u x ∂μ := by
  have he (v) (hv : 0 ≤ v) : Measurable (future A F ρ v) :=
    (measurable_const.mul (borel_total hF A hv)).exp
  have hi (v) (hv : 0 ≤ v) : Integrable (future A F ρ v ∘ A.act (-t)) μ :=
    (hm _).integrable_comp_of_integrable (borel_exp A hF hb ρ hv)
  have hs : (fun x => past A F ρ t x * future A F ρ u x) =
      future A F ρ (t+u) ∘ A.act (-t) := by
    funext x
    simp only [Function.comp_apply,past,future,borel_add hF hb A t u,A.add,
      add_neg_cancel,A.zero,mul_add,exp_add]
  rw [hs]
  exact ⟨hi t ht,hi _ (add_nonneg ht hu),(integral_time hm (he t ht) (-t)).symm,
    (integral_time hm (he _ (add_nonneg ht hu)) (-t)).symm⟩

end Flows.Anosov.Visits
