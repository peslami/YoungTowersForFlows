module

public import Flows.Anosov.Sections.SectionBoxVisit

/-! # Successive visits on one forward orbit -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X : Type} [MeasurableSpace X]

/-- One chain over an initial label.
For each index the unstable label is fixed. The stable coordinate and
the height may vary along the chain, subject to the same bound.
The integral of the visit vanishes away from the projected set. -/
def VisitChain (U : Passage.Box A) (G : M → ℝ) (Z : Set ℝ)
    (l : X → ℝ) (F : X → X) (τ : X → ℝ) (T H : ℝ) (x : X) :=
  ∃ p : ℕ → M, ∀ i : ℕ,
    let u := F^[i] x
    (∃ v ∈ labels U, ∃ s : ℝ, |s| ≤ T ∧ p i = strong (outer_origin U) ((l u,v),s)) ∧
    p (i+1) = A.act (τ u) (p i) ∧
    total A G (τ u) (p i) ≤ Z.indicator (fun _ => H) (l u)

/-- Recurrence on the first interval.
Here the measure is the normalized first marginal. The functions
of the exponent are the same as in the displacement estimates. -/
def RecurrentWeights (ν : Measure X) (F : X → X) (τ : X → ℝ)
    (Z : Set X) (w : ℝ → X → ℝ) : Prop :=
  (∃ c > 0, Integrable (fun x => exp (c * τ x)) ν) ∧
  MeasurableSet Z ∧ 0 < ν Z ∧
  ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    Measurable (w ε) ∧ (∀ x, 1 ≤ w ε x) ∧ Integrable (w ε) ν ∧
    (∫ x, w ε x ∂ν) ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂ν,
      w ε (F^[n] x) ≤ exp (C * ε * n) * w ε x ∧
      w ε (F^[n] x) ≤ exp (ε * (C - c * n)) * w ε x +
        C * ε * ∑ i ∈ Finset.range n, Z.indicator (w ε) (F^[i] x)

end Flows.Anosov.Records
