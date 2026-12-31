module

public import Flows.Anosov.Plante.PlanteLoops

/-! # Topological mixing from a nonzero circuit -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Mixing from one circuit.
Use arbitrarily small loops together with exponential joining and transitivity. -/
theorem SmallCircuit.topMixing (h : A.SmallCircuit) (ht : A.Transitive) : A.TopMixing :=
  Plante.mixing_of_loops ht (Plante.local_product A) (Plante.small_loops h)

/-- Sufficient direction of the mixing criterion.
Apply the geometric circuit criterion to the two strong foliations. -/
theorem topMixing_of_not_joint (ht : A.Transitive) (h : ¬ A.JointlyIntegrable) : A.TopMixing :=
  (A.small_iff_not_joint.mpr h).topMixing ht

end Flows.Anosov.Flow
