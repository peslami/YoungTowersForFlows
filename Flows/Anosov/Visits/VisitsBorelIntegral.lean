module

public import Flows.Anosov.Visits.VisitsIntegral

/-! # Orbit integrals of bounded Borel observables -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {t : ℝ}

/-- Measurability of the orbit integral.
Integrate over the given nonnegative time interval. -/
theorem borel_total (h : Measurable F) (A : Flow M) (ht : 0 ≤ t) :
    Measurable (total A F t) := by
  have hm : Measurable (fun z : M × ℝ => F (A.act z.2 z.1)) :=
    h.comp (A.joint.comp continuous_swap).measurable
  unfold total
  simp only [intervalIntegral.integral_of_le ht]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of the time mean.
Multiply the Borel orbit integral by the inverse time. -/
theorem borel_mean (h : Measurable F) (A : Flow M) (ht : 0 ≤ t) :
    Measurable (mean A F t) :=
  measurable_const.mul (borel_total h A ht)

/-- Additivity for Borel observables.
Use boundedness to integrate over both signed intervals. -/
theorem borel_add (h : Measurable F) (hb : ∀ x, |F x| ≤ B) (A : Flow M) :
    AdditiveTime A F := by
  have hi (x : M) (s t : ℝ) : IntervalIntegrable (fun u => F (A.act u x)) volume s t := by
    have hm : Measurable (fun u => F (A.act u x)) :=
      h.comp (A.joint.comp (continuous_id.prodMk continuous_const)).measurable
    rw [intervalIntegrable_iff]
    apply (integrableOn_const (C := B) (by rw [Real.volume_uIoc]; finiteness)).mono'
      hm.aestronglyMeasurable
    exact ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hb _)
  intro s t x
  unfold total
  simp_rw [A.add]
  rw [intervalIntegral.integral_comp_add_right (f := fun u => F (A.act u x)),
    zero_add,add_comm t s,intervalIntegral.integral_add_adjacent_intervals
      (hi x _ _) (hi x _ _)]


end Flows.Anosov.Visits
