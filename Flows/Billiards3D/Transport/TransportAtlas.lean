import Flows.Billiards3D.Transport.TransportFrame

/-! # Timed charts at all depths -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

/-- Control of all intermediate sections. -/
structure Leaf (D : Disk) (l : ℝ) (k : ℕ) (K M C : ℝ) (m : StdPair) (ψ : E2 → E2)
    : Prop extends Branch D.T D.P D.F D.τ D.g D.z (l • D.a) D.δ k K
      (M * D.P.νs D.P.a ^ k) C m ψ where
  inverse : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ u ∈ m.D, ∀ v ∈ m.D,
    ‖D.pos i (ψ u,l) - D.pos i (ψ v,l)‖ ≤
      D.P.Kf * D.P.νs D.P.a ^ (k-i) * ‖m.pos u-m.pos v‖

/-- Measured atlas over one disk.
All positive depths use the same constants. Any exceptional set on a
descendant must be null in the two planar coordinates of that chart. -/
def Atlas (D : Disk) (K M C : ℝ) : Prop :=
  ∀ l ∈ Ioo (0:ℝ) 1, ∀ k : ℕ, 0 < k →
    ∀ Q : StdPair → (E2 → E2) → E2 → Prop,
    (∀ m ψ, D.Leaf l k K M C m ψ → ∀ᵐ u ∂volume, u ∈ m.D → Q m ψ u) →
    ∀ᵐ y ∂volume.restrict (ball D.z D.δ),
      ∃ m ψ, D.Leaf l k K M C m ψ ∧ ∃ u ∈ m.D, ψ u = y ∧ Q m ψ u

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
