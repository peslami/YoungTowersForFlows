module

public import Flows.Anosov.Geometry.Adapted

/-! # Strong lifts of coordinate sides -/

@[expose] public section
noncomputable section
open Manifold Set
namespace Flows.Anosov.Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Strong side.
Lift the affine segment along the chosen strong direction. -/
def StrongSide (b : Chart M) (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (p q : M) (u v : ℝ × ℝ) : Prop :=
  ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧ ContMDiffOn I₁ I₃ 1 γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ b.source ∧ (b (γ t)).1 = (1-t) • u + t • v) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv I₁ I₃ γ t 1 ∈ L (γ t)

/-- Nontrivial circuit in a flow box.
Lift all four sides successively and require distinct endpoints on one orbit. -/
def SmallCircuit (A : Flow M) : Prop :=
  ∃ (b : Chart M) (x x' y y' : ℝ) (p q r s p' : M), A.Adapted b ∧ x ≠ x' ∧ y ≠ y' ∧
    StrongSide b A.unstable p q (x,y) (x',y) ∧
    StrongSide b A.stable q r (x',y) (x',y') ∧
    StrongSide b A.unstable r s (x',y') (x,y') ∧
    StrongSide b A.stable s p' (x,y') (x,y) ∧
    p' = A.act ((b p').2 - (b p).2) p ∧ p' ≠ p

end Flows.Anosov.Flow
