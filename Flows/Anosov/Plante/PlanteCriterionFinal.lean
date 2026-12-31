module

public import Flows.Anosov.Plante.PlantePlaneComplete

/-! # Plante criterion and the circuit time -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Mixing excludes joint integrability.
The torus model would give a primitive on the section and obstruct mixing. -/
theorem TopMixing.not_joint (ht : A.TopMixing) : ¬ A.JointlyIntegrable := by
  intro hj
  obtain ⟨ι,hi,⟨F⟩⟩ := clock_atlas hj
  obtain ⟨G⟩ := F.integral
  exact (G.toral ht).obstruction ht

/-- Nonzero circuit time.
Use the equivalence between failure of joint integrability and a small nonzero circuit. -/
theorem TopMixing.circuit (ht : A.TopMixing) : A.SmallCircuit :=
  A.small_iff_not_joint.mpr ht.not_joint

/-- Plante criterion for a transitive flow.
Combine both directions with the geometric characterization by circuit time. -/
theorem plante (ht : A.Transitive) :
    (A.TopMixing ↔ ¬ A.JointlyIntegrable) ∧
    (¬ A.JointlyIntegrable ↔ A.SmallCircuit) :=
  ⟨⟨TopMixing.not_joint,topMixing_of_not_joint ht⟩,A.small_iff_not_joint.symm⟩

end Flows.Anosov.Flow
