module

public import Flows.Framework.Mixing.Thickened

/-! # A short-time layer estimate for fixed observations -/

@[expose] public section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework
open Thickening
variable {X Y M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {μ : Measure M} {A B L K ξ γ α δ t c : ℝ} {g k : M → ℝ}

/-- Boundary layer test. On every short orbit segment
either the cutoff is identically one or the displacement from its center
is at most a constant times the duration. -/
structure FixedLayer (ψ : BorelFlow M) (μ : Measure M) (B : ℝ) : Prop where
  pos : 0 < B
  test : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ k : M → ℝ, HolderControl k 1 (B/δ) ∧
    (∀ p, 0 ≤ k p) ∧ (∫ p, k p ∂μ) ≤ B*δ ∧
    ∀ p, (∀ s : ℝ, |s| ≤ δ → k (ψ.act s p) = 1) ∨
      (∀ s : ℝ, |s| ≤ δ → dist (ψ.act s p) p ≤ B*δ)

end Flows.Framework
