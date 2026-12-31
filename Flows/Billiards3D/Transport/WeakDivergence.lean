import Flows.Billiards3D.Transport.PartsFlux

/-! # Divergence in a planar chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

/-- Divergence in orthonormal coordinates. -/
def divergence (Z : E2 → E2) (x : E2) :=
  ∑ i : Fin 2, fderiv ℝ (fun u => ⟪Z u,EuclideanSpace.single i (1:ℝ)⟫) x
    (EuclideanSpace.single i 1)

end Flows.Billiards3D.Front.Rotation
