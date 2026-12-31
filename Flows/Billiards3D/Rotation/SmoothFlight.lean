import Flows.Billiards3D.Transport.StartVariation

/-! # Coordinates invariant under free flight -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

/-- Position and velocity at a fixed reference time. -/
def chart (τ : ℝ) (x : J) : X := (x.1.1 - (x.2-τ) • x.1.2,x.1.2)

/-- Local bound in flight coordinates. -/
def LocalBound (K : Set J) (φ : J → ℝ) (M : ℝ) :=
  ∀ x ∈ K, ∃ r > 0, ∀ y ∈ K ∩ ball x r, ∀ z ∈ K ∩ ball x r,
    |φ y - φ z| ≤ M * dist (chart x.2 y) (chart x.2 z)

end Flows.Billiards3D.Front.Smoothing
