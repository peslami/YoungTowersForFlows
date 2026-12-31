import Flows.Billiards3D.Transport.TransportBranch
import Flows.Billiards3D.Transport.TransportMatch
import Flows.Billiards3D.Transport.TransportSigned

/-! # Angular and tangential weights on the initial labels -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

/-- Curvature of the obstacle at a contact. -/
def obstacleK (T : Table) (q : E3) : ℝ := by
  classical
  exact if h : ∃ b : Fin T.k × (Fin 3 → ℤ), ‖q-T.ctr b.1 b.2‖ = T.radius b.1 then
    (T.radius h.choose.1)⁻¹ else 0

/-- Evaluation at a specified obstacle. -/
theorem obstacleK_eq {T : Table} {i : Fin T.k} {z : Fin 3 → ℤ} {q : E3}
    (h : ‖q-T.ctr i z‖ = T.radius i) : obstacleK T q = (T.radius i)⁻¹ := by
  have e : ∃ b : Fin T.k × (Fin 3 → ℤ), ‖q-T.ctr b.1 b.2‖ = T.radius b.1 := ⟨(i,z),h⟩
  rw [obstacleK,dite_eq_left e,show e.choose = (i,z) from obstacle_unique e.choose_spec h]

/-- Data of one interval of tilts. -/
structure Disk where
  T : Table
  P : Params
  F : Plane
  τ : E2 → ℝ
  g : E2 → E2
  z : E2
  a : E2
  δ : ℝ
  e : ℝ
  θ : ℝ
  m : E2 → ℝ

namespace Disk
variable (D : Disk)

/-- Raw observation at fixed tilt. -/
def sectionMap (k : ℕ) (l : ℝ) (u : E2) := History.raw D.T D.P D.F D.τ D.g D.z D.a k (u,l)

/-- Current section state. -/
def pos (k : ℕ) (p : Label) := (D.sectionMap k p.2 p.1).1

/-- Current curvature. -/
def K (k : ℕ) (p : Label) := bend (D.sectionMap k p.2) p.1

/-- Current contact position. -/
def contact (k : ℕ) (p : Label) :=
  (D.pos k p).1 + D.T.tau1 (D.pos k p) • (D.pos k p).2

/-- One angular factor. -/
def N (k : ℕ) (p : Label) :=
  Angular.normal (obstacleK D.T (D.contact k p)) (D.T.nrm (D.contact k p))
    (D.pos k p).2 (D.T.tau1 (D.pos k p)) D.P.sf (D.K k p)

/-- Angular vector before truncation. -/
def angle : ℕ → Label → E3
  | 0 => fun p => vertical D.F D.g D.a p.2 p.1
  | k+1 => fun p => D.N k p (angle k p)

/-- Tangent displacement in the original disk. -/
def displacement (k : ℕ) (p : Label) :=
  recover (spatial (D.sectionMap k p.2) p.1)
    (Angular.tangent (obstacleK D.T (D.contact k p)) (D.T.nrm (D.contact k p))
      (D.pos k p).2 (D.T.tau1 (D.pos k p)) D.P.sf (D.K k p) (D.angle k p))

/-- Current cutoff. -/
def cut (k : ℕ) (p : Label) := globalCut D.T D.P (width D.δ D.e D.θ k) (D.pos k p)

/-- Density on entering a section. -/
def weight (k : ℕ) (p : Label) :=
  D.δ^2 * D.m p.1 * ∏ i ∈ Finset.range k, D.cut i p

/-- Angular density. -/
def v (k : ℕ) (p : Label) :=
  if p.2 ∈ Ioo (0:ℝ) 1 then D.weight k p • D.angle k p else 0

/-- Tangent flux. -/
def Y (k : ℕ) (p : Label) :=
  if p.2 ∈ Ioo (0:ℝ) 1 then D.weight (k+1) p • D.displacement k p else 0

/-- Angular derivative of the cutoff. -/
def Z (k : ℕ) (p : Label) :=
  if p.2 ∈ Ioo (0:ℝ) 1 then D.weight k p *
    cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k) (D.pos k p) (D.angle k p) else 0

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
