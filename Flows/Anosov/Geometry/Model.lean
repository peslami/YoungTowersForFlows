module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth three-dimensional Anosov flows -/

@[expose] public section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Topology

namespace Flows.Anosov

/-- Model space.
Use Euclidean three-space for the manifold charts. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Continuous line field.
Require a nonvanishing continuous local section spanning each fiber. -/
def LineField [IsManifold I₃ 1 M] (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)) : Prop :=
  ∀ x, ∃ (U : Set M) (v : ∀ y : M, TangentSpace I₃ y),
    IsOpen U ∧ x ∈ U ∧ ContinuousOn (fun y => (⟨y, v y⟩ : TangentBundle I₃ M)) U ∧
      ∀ y ∈ U, v y ≠ 0 ∧ L y = Submodule.span ℝ {v y}

/-- Three-dimensional Anosov flow.
Use a smooth Riemannian metric on the closed connected manifold.
The generator and fixed-time maps are of class C³. Both hyperbolic
estimates use positive elapsed time, reversing time on the unstable line. -/
structure Flow (M : Type) [MetricSpace M] [ChartedSpace Space M] where
  compact : CompactSpace M
  connected : ConnectedSpace M
  [smooth : IsManifold I₃ ∞ M]
  [metric : RiemannianBundle (fun x : M => TangentSpace I₃ x)]
  [regular : IsContMDiffRiemannianBundle I₃ ∞ Space (fun x : M => TangentSpace I₃ x)]
  [distance : IsRiemannianManifold I₃ M]
  act : ℝ → M → M
  zero : ∀ x, act 0 x = x
  add : ∀ s t x, act s (act t x) = act (s+t) x
  joint : Continuous (Function.uncurry act)
  spatial : ∀ t, ContMDiff I₃ I₃ 3 (act t)
  X : ∀ x : M, TangentSpace I₃ x
  generator : ContMDiff I₃ (I₃).tangent 3 (fun x => (⟨x, X x⟩ : TangentBundle I₃ M))
  trajectories : ∀ x, IsMIntegralCurve (fun t => act t x) X
  nonzero : ∀ x, X x ≠ 0
  stable : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)
  unstable : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)
  stable_line : LineField stable
  unstable_line : LineField unstable
  splitting : ∀ x, stable x ⊔ Submodule.span ℝ {X x} ⊔ unstable x = ⊤
  invariant : ∀ t x v,
    (v ∈ stable x ↔ mfderiv I₃ I₃ (act t) x v ∈ stable (act t x)) ∧
    (v ∈ unstable x ↔ mfderiv I₃ I₃ (act t) x v ∈ unstable (act t x))
  hyperbolic : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
    (∀ v ∈ stable x, ‖mfderiv I₃ I₃ (act t) x v‖ ≤ C * Real.exp (-c*t) * ‖v‖) ∧
    (∀ v ∈ unstable x, ‖mfderiv I₃ I₃ (act (-t)) x v‖ ≤ C * Real.exp (-c*t) * ‖v‖)


end Flows.Anosov
