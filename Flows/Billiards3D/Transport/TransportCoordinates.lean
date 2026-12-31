import Flows.Billiards3D.Transport.TransportJetBound

/-! # Projection onto the initial plane or a timed descendant -/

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

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

variable {l L R : ℝ} {m : StdPair} {ψ : E2 → E2} {x : E2} {V : Set E2}

local notation "Map" => E3 →L[ℝ] E2

/-- Two coordinate systems for a transverse displacement. -/
def Coordinates (D : Disk) (U : Bounds) (l : ℝ) (k : ℕ) (ψ : E2 → E2) (S : Set E2)
    (R : E2 → Map) : Prop :=
  (k = 0 ∧ ψ = id ∧ S = ball D.z D.δ ∧
    R = fun x => Transverse.along D.F (slope D.g (l • D.a) x)) ∨
  ∃ m, D.Leaf l k U.K U.M U.C m ψ ∧ S = m.D ∧
    R = fun x => Chart.shift
      (Chart.readout m.toStdGraph,height D.T D.P m x,sectionK D.T D.P m x)

/-- Tangent vector on the physical front. -/
def tangent (D : Disk) (k : ℕ) (p : Label) :=
  Angular.tangent (obstacleK D.T (D.contact k p)) (D.T.nrm (D.contact k p))
    (D.pos k p).2 (D.T.tau1 (D.pos k p)) D.P.sf (D.K k p) (D.angle k p)

/-- Tangent vector expressed in chart coordinates. -/
def projected (D : Disk) (l : ℝ) (k : ℕ) (ψ : E2 → E2) (R : E2 → Map) (x : E2) :=
  R x (D.tangent k (ψ x,l))

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
