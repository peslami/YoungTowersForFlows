module

public import Flows.Anosov.Orientation.OrientationPartition
public import ErgodicTheory.Observables.Bounds

/-! # Equilibrium measures and decay of correlations -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    (A : Flow M)

/-- Invariant measures of mass one.
Require invariance at every time in the variational principle. -/
def Invariant (μ : Measure M) :=
  μ univ = 1 ∧ ∀ t : ℝ, MeasurePreserving (A.act t) μ μ

/-- Variational functional.
Add the integral of the potential to the time-one entropy. -/
def energy (φ : M → ℝ) (μ : Measure M) : EReal :=
  A.entropy μ + ((∫ x, φ x ∂μ : ℝ) : EReal)

/-- Variational pressure.
Take the supremum over the invariant measures of mass one. -/
def pressure (φ : M → ℝ) : EReal :=
  ⨆ μ : Measure M, ⨆ _ : A.Invariant μ, A.energy φ μ

/-- Equilibrium for a Hölder potential.
Require the variational inequality against every invariant measure of mass one. -/
def Equilibrium (φ : M → ℝ) (μ : Measure M) : Prop :=
  (∃ α K : ℝ, 0 < α ∧ α ≤ 1 ∧ HolderControl φ α K) ∧ A.Invariant μ ∧
  ∀ ν : Measure M, A.Invariant ν → A.energy φ ν ≤ A.energy φ μ

variable [BorelSpace M]

/-- Underlying Borel flow.
Use the original action at all times and on the entire manifold. -/
def borelFlow : BorelFlow M where
  act := A.act
  measurable := by
    let := A.compact
    exact A.joint.measurable
  zero := A.zero
  add s t x := (A.add s t x).symm

/-- Exponential mixing.
Choose positive constants separately for each pair of Hölder exponents. -/
def ExponentialMixing (μ : Measure M) (𝕜 : Type*) [RCLike 𝕜] :=
  ∀ α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CorrelationRate A.borelFlow μ 𝕜 α β C c

end Flows.Anosov.Flow
