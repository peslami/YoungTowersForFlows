module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ErgodicTheory.Suspension.BorelFlow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Hölder observables and uniform correlation estimates -/

@[expose] public section
open MeasureTheory
namespace Flows.Framework
variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E]

/-- Common Hölder bound. A bound for the
sum of the supremum norm and Hölder seminorm bounds each term
separately. The case of exponent one gives Lipschitz tests. -/
structure HolderControl (f : M → E) (α K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ x, ‖f x‖ ≤ K
  variation : ∀ x y, ‖f x - f y‖ ≤ K * dist x y ^ α

variable [MeasurableSpace M] {𝕜 : Type*} [RCLike 𝕜]

/-- Correlation. The product uses both
observables directly, also for complex functions. -/
noncomputable def correlation (ψ : BorelFlow M) (μ : Measure M) (f g : M → 𝕜) (t : ℝ) :=
  (∫ x, f x * g (ψ.act t x) ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)

/-- Uniform correlation estimate. The
constants are independent of the observables and the time. -/
def CorrelationRate (ψ : BorelFlow M) (μ : Measure M) (𝕜 : Type*) [RCLike 𝕜]
    (α β P d : ℝ) : Prop :=
  ∀ (f g : M → 𝕜) (K L : ℝ), HolderControl f α K → HolderControl g β L →
    ∀ t : ℝ, 0 ≤ t → ‖correlation ψ μ f g t‖ ≤ P * Real.exp (-d*t) * K * L

end Flows.Framework
