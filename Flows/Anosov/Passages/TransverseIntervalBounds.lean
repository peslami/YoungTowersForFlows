module

public import Flows.Anosov.Passages.TransverseFormula
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Power bounds for coordinate measures -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov

/-- Interval bounds.
Compare relative mass with powers of relative length for all nondegenerate nested intervals. -/
def IntervalBounds (ν : Measure ℝ) (I : Set ℝ) : Prop :=
  ∃ A η c C : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∀ D Q : Set ℝ, OrdConnected D → OrdConnected Q → D ⊆ Q → Q ⊆ I →
    (interior D).Nonempty → 0 < ν.real D ∧
    c * (volume.real D / volume.real Q) ^ A ≤ ν.real D / ν.real Q ∧
    ν.real D / ν.real Q ≤ C * (volume.real D / volume.real Q) ^ η

end Flows.Anosov
