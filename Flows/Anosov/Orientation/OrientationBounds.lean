module

public import Flows.Anosov.Orientation.OrientationRate

/-! # Comparison of time-one entropies -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M]
    [ChartedSpace Space M] [ChartedSpace Space N] {A : Flow M} {B : Flow N}
    {μ : Measure M} [IsFiniteMeasure μ] {ν : Measure N}

/-- Comparison by finite refinements.
Apply the rate estimate to each partition before taking the supremum. -/
theorem entropy_le (hμ : μ univ = 1) (hi : MeasurePreserving (A.act 1) μ μ)
    (h : ∀ r : Partition N, ∃ (q : Partition M) (c : ℝ), ∀ n,
      B.refinedEntropy ν r n ≤ A.refinedEntropy μ q n + c) :
    B.entropy ν ≤ A.entropy μ := by
  apply iSup_le
  intro r
  obtain ⟨q,c,hq⟩ := h r
  refine le_trans (Cells.rate (A.subadditive q hμ hi) ?_ hq) (le_iSup
    (fun p : Partition M => ⨅ n : ℕ, ((A.refinedEntropy μ p (n+1) / ((n:ℝ)+1) : ℝ) : EReal)) q)
  intro n
  rw [word_entropy]
  exact Cells.nonneg hμ _

end Flows.Anosov.Flow
