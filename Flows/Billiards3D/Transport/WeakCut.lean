import Flows.Billiards3D.Transport.TransportRay

/-! # Initial and descendant coordinates for a retained ray -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk

/-- Choice of coordinates at a point.
At depth zero the starting plane itself supplies the coordinates. -/
def At (D : Disk) (U : Bounds) (l : ℝ) (k : ℕ) (ψ : E2 → E2) (x : E2) : Prop :=
  (k = 0 ∧ ψ = id) ∨ ∃ m, D.Leaf l k U.K U.M U.C m ψ ∧ x ∈ m.D

end Flows.Billiards3D.Front.Rotation.Transport.Disk
