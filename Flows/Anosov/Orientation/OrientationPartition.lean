module

public import Flows.Anosov.Geometry.Model
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Entropy of the time-one map -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Measurable partition.
Represent a finite partition by a measurable assignment of labels. -/
structure Partition (M : Type) [MeasurableSpace M] where
  k : ℕ
  code : M → Fin k
  measurable : Measurable code

/-- Refinement entropy.
Sum the entropy contributions of all words of the chosen length. -/
def refinedEntropy (μ : Measure M) (p : Partition M) (n : ℕ) : ℝ :=
  ∑ w : (Fin n → Fin p.k),
    let m := μ.real {x | ∀ i : Fin n, p.code ((A.act 1)^[i.val] x) = w i}
    (-m) * Real.log m

/-- Time-one entropy.
Take the supremum over finite partitions of the infima of the entropy per step. -/
def entropy (μ : Measure M) : EReal :=
  ⨆ p : Partition M, ⨅ n : ℕ, ((A.refinedEntropy μ p (n+1) / ((n:ℝ)+1) : ℝ) : EReal)

end Flows.Anosov.Flow
