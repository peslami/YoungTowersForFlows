module

public import Flows.Anosov.Visits.VisitsBox

/-! # Time translation of the exponential integral -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Integrability of the two factors.
Apply compactness before integrating their product. -/
theorem factors (A : Flow M) (hF : Continuous F) (ρ t u : ℝ) :
    Integrable (past A F ρ t) μ ∧ Integrable (future A F ρ u) μ ∧
    Integrable (fun x => past A F ρ t x * future A F ρ u x) μ := by
  have : CompactSpace M := A.compact
  have hp : Continuous (past A F ρ t) :=
    (continuous_const.mul ((total_continuous A hF t).comp
      (A.joint.comp (continuous_const.prodMk continuous_id)))).rexp
  have hq : Continuous (future A F ρ u) := (continuous_const.mul (total_continuous A hF u)).rexp
  exact ⟨hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    moment_integrable A hF _ _,
    (hp.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

omit [IsFiniteMeasure μ] in
/-- Time translation.
Split the orbit integral at the joining point and use invariance. -/
theorem split_integral (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Continuous F) (ρ t u : ℝ) :
    moment A μ F ρ t = (∫ x, past A F ρ t x ∂μ) ∧
    moment A μ F ρ (t+u) = ∫ x, past A F ρ t x * future A F ρ u x ∂μ := by
  have he (v) : Measurable (future A F ρ v) :=
    (continuous_const.mul (total_continuous A hF v)).rexp.measurable
  refine ⟨(integral_time ht (he t) (-t)).symm,?_⟩
  refine (integral_time ht (he (t+u)) (-t)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [future,total_add A hF,A.add,add_neg_cancel,A.zero,mul_add,exp_add]
  rfl


end Flows.Anosov.Visits
