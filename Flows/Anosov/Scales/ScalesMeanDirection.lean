module

public import Flows.Anosov.Scales.ScalesCases

/-! # Choosing the initial direction -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Relative Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {m : ℝ}

/-- Double reversal.
Recover the original flow and generator. -/
theorem twice_backward (A : Flow M) : A.backward.backward = A := by
  cases A
  unfold Flow.backward
  simp only [neg_neg]

/-- Joint integrability under reversal.
Exchange the summands in the tangent plane. -/
theorem joint_backward (A : Flow M) :
    A.backward.JointlyIntegrable ↔ A.JointlyIntegrable := by
  unfold Flow.JointlyIntegrable
  have hs (p : M) : A.backward.stable p ⊔ A.backward.unstable p =
      A.stable p ⊔ A.unstable p := sup_comm _ _
  simp only [hs]

/-- Sign of the mean.
Use the original volume also for the reversed flow. -/
theorem mean_direction [MeasurableSpace M] (h : Reference A V) (μ : Measure M) :
    (∫ p, divergence h p ∂μ) ≤ 0 ∨ (∫ p, divergence (reverse_reference h) p ∂μ) < 0 := by
  rw [backward_mean h (reverse_reference h),neg_lt_zero]
  exact le_or_gt _ _

end Flows.Anosov.Scales
