module

public import Flows.Anosov.Equilibrium.Principle
public import ErgodicTheory.MetricEntropy

/-! # Time-one entropy in the variational principle -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Flow
open MeasureTheory

/-- Identification of finite measurable partitions.
Keep the original labels in both directions. -/
def partitionEquiv (M : Type) [MeasurableSpace M] : Partition M ≃ ErgodicTheory.Partition M where
  toFun p := ⟨p.k,p.code,p.measurable⟩
  invFun p := ⟨p.k,p.code,p.measurable⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [ChartedSpace Space M]
    (A : Flow M) (μ : Measure M)

/-- Time-one refinements.
Every word cell has exactly the same measured mass. -/
theorem refinedEntropy_timeOne (p : Partition M) (n : ℕ) :
    A.refinedEntropy μ p n =
      ErgodicTheory.refinedEntropy (A.act 1) μ (partitionEquiv M p) n := rfl

/-- Time-one metric entropy.
The partition equivalence preserves all positive word lengths. -/
theorem entropy_timeOne :
    A.entropy μ = ErgodicTheory.metricEntropy (A.act 1) μ :=
  (partitionEquiv M).iSup_comp (g := ErgodicTheory.partitionEntropy (A.act 1) μ)

/-- Energy in terms of metric entropy.
Use the same time-one map for every potential in the variational principle. -/
theorem energy_timeOne (φ : M → ℝ) :
    A.energy φ μ = ErgodicTheory.metricEntropy (A.act 1) μ +
      ((∫ x, φ x ∂μ : ℝ) : EReal) := by
  rw [energy,entropy_timeOne]

end Flows.Anosov.Flow
