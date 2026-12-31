module

public import Flows.Anosov.Equilibrium.TransitiveEquilibrium
public import Flows.Anosov.AdaptedMetric.MetricGeometric

/-! # Geometric pressure for a transitive Anosov flow -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Flow
open Equilibrium Flows.Anosov.Flow.Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Geometric pressure in the original metric.
The length comparison fixes the common exponent at zero for the adapted
metric. Invariant integrals of the geometric potential are unchanged
when returning to the original metric. -/
theorem Transitive.geometric_pressure (ht : A.Transitive) :
    A.pressure (potential A) = 0 := by
  obtain ⟨G⟩ := A.adapted_metric
  obtain ⟨_,U,_,_⟩ := (@geometric_products M G.space _ G.model G.a ht G.pos
    (fun t ht x => (G.multipliers t ht x).1)
    (fun t ht x => (G.multipliers t ht x).2)).exists
  rw [← G.geometric_pressure]
  obtain ⟨_,_,ha,hf⟩ := @potential_holder M G.space _ G.model
  exact (@product_equilibrium M G.space _ G.model _ _ _ _ _ _ U hf ha).1.trans EReal.coe_zero

end Flows.Anosov.Flow
