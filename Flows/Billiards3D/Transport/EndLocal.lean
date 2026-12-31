import Flows.Billiards3D.Transport.GuardVertical
import Flows.Billiards3D.Fronts.FrontHolderRate
import Flows.Billiards3D.Collision.MotionSection

/-! # The terminal part of the orbit observation -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

/-- Unit time cutoff.
The endpoint argument needs only a Lipschitz transition. -/
def ramp (r : ℝ) := min 1 (max r 0)

/-- Difference of two consecutive cutoffs.
Use one at the initial plane. At each later section the preceding
impact is one section offset earlier than the section time. -/
def delta (T : Table) (P : Params) (initial : Bool) (t s : ℝ) (x : X) :=
  (if initial then 1 else ramp ((t-s+P.sf)/P.sf)) - ramp ((t-s-T.tau1 x)/P.sf)

/-- Retained terminal observation.
Here s is the time at which x is reached. -/
def test (hT : T.FiniteHorizon) (P : Params) (initial : Bool) (t σ : ℝ)
    (g : Phase T → ℝ) (x : X) (s : ℝ) :=
  Guard.globalCut T P σ x * (delta T P initial t s x * g ((flow hT).act (t-s) (project hT x)))

/-- The cutoff takes values in the unit interval. -/
theorem ramp_range (r : ℝ) : ramp r ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩

/-- Lipschitz continuity of the cutoff. -/
theorem ramp_gap (u v : ℝ) : |ramp u-ramp v| ≤ |u-v| := by
  unfold ramp
  rw [abs_le]
  have h := abs_le.mp (le_refl |u-v|)
  constructor <;> grind

end Flows.Billiards3D.Front.EndLocal
