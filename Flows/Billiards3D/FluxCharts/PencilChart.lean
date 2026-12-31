import Flows.Billiards3D.TangentDirections.PencilGradient

/-! # Gnomonic charts on the direction sphere -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

open Curvature

def chart (p₀ y : E3) := direct (p₀+y)

end Flows.Billiards3D.Section.Polygon.Pencil
end
