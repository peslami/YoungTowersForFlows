module

public import Flows.Anosov.AdaptedMetric.MetricComparison

/-! # Simultaneous contraction in a smooth auxiliary metric -/

@[expose] public section
open Set Manifold Bundle
open scoped ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- A smooth Riemannian witness for CPZ Definition
5.3. The ambient distance and the potential are kept fixed. -/
def FlowMetric (A : Flow M) : Prop :=
  ∃ g : RiemannianBundle (fun x : M => TangentSpace I₃ x),
    (letI := A.smooth
     letI := g
     IsContMDiffRiemannianBundle I₃ ∞ Space (fun x : M => TangentSpace I₃ x)) ∧
    ∃ a : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
      (∀ v ∈ A.stable x, lengthIn g (A.act t x) (A.push t x v) ≤ a ^ t * lengthIn g x v) ∧
      (∀ v ∈ A.unstable x, lengthIn g (A.act (-t) x) (A.push (-t) x v) ≤ a ^ t * lengthIn g x v)

end Flows.Anosov.Smoothing
end
