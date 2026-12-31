module

public import Flows.Anosov.Visits.VisitsRatio

/-! # Measurability of deficits and weights -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε t : ℝ}

/-- Measurability at fixed time.
Integrate in time with a varying initial point. -/
theorem Visit.total_measurable (h : Visit χ) (A : Flow M) (ht : 0 ≤ t) :
    Measurable (total A χ t) := by
  have hm : Measurable (fun z : M × ℝ => χ (A.act z.2 z.1)) :=
    h.measurable.comp (A.joint.comp continuous_swap).measurable
  unfold total
  simp only [intervalIntegral.integral_of_le ht]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Continuity in duration.
Vary the endpoint of an integral on a single orbit. -/
theorem Visit.duration (h : Visit χ) (A : Flow M) (x : M) :
    Continuous (fun t => total A χ t x) :=
  intervalIntegral.continuous_primitive (h.integrable A x) 0

/-- Measurability of the deficit.
Use continuity in duration to take the supremum. -/
theorem Visit.deficit_measurable (h : Visit χ) (A : Flow M) (a : ℝ) :
    Measurable (deficit A χ a) := by
  let f (t : Ici (0:ℝ)) (x : M) := ENNReal.ofReal (a*t.val-total A χ t.val x)
  have he : deficit A χ a = ⨆ t, f t := by
    funext x
    rw [iSup_apply]
    exact (iSup_subtype (p := fun t : ℝ => 0 ≤ t)
      (f := fun t => ENNReal.ofReal (a*t-total A χ t x))).symm
  rw [he]
  apply measurable_iSup_of_lowerSemicontinuous
  · exact fun t => (measurable_const.sub (h.total_measurable A t.property)).ennreal_ofReal
  intro x
  refine Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp
    ((continuous_const.mul continuous_subtype_val).sub ((h.duration A x).comp continuous_subtype_val))

/-- Measurability of the weight.
Separate the infinite level set. -/
theorem Visit.weight_measurable (h : Visit χ) (A : Flow M) (a ε : ℝ) :
    Measurable (weight A χ a ε) := by
  have hm := h.deficit_measurable A a
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
    (measurable_const.mul hm.ennreal_toReal).exp.ennreal_ofReal


end Flows.Anosov.Visits
