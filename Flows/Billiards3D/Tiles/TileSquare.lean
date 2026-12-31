import Flows.Billiards3D.Rectangles.SmallProjection

/-! # TileSquare -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {C : ℝ}

/-- Half-open grid squares, their open middle
halves and the concentric open squares of twice the side. -/
def square (p : Plane) (b : ℝ) := {x : Plane | ∀ i, x i ∈ Ico (p i) (p i+b)}
/-- Core. -/
def core (p : Plane) (b : ℝ) :=
  {x : Plane | ∀ i, x i ∈ Ioo (p i+b/4) (p i+3*b/4)}
/-- Wide. -/
def wide (p : Plane) (b : ℝ) :=
  {x : Plane | ∀ i, x i ∈ Ioo (p i-b/2) (p i+3*b/2)}

variable {x y p : Plane} {b : ℝ}

/-- Half-open squares are measurable. -/
theorem square_measurable (p : Plane) (b : ℝ) : MeasurableSet (square p b) := by
  rw [square,ofPred_forall]
  exact MeasurableSet.iInter (fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico)

/-- A point of the middle half stays in its square
after an error of at most one quarter of the side. -/
theorem inner_square (hx : x ∈ core p b) (h : dist x y ≤ b/4) : y ∈ square p b := by
  intro i
  have hd := (PiLp.dist_apply_le x y i).trans h
  rw [Real.dist_eq,abs_le] at hd
  constructor <;> linarith only [(hx i).1,(hx i).2,hd.1,hd.2]

/-- Conversely, points over a square have their
affine coordinates in its double. -/
theorem outer_square (hy : y ∈ square p b) (h : dist x y ≤ b/4) :
    x ∈ wide p b := by
  intro i
  have hd := (PiLp.dist_apply_le x y i).trans h
  rw [Real.dist_eq,abs_le] at hd
  constructor <;> linarith only [(hy i).1,(hy i).2,hd.1,hd.2]

end Flows.Billiards3D.Section.Tiles
