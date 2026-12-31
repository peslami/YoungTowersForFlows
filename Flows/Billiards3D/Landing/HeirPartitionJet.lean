import Flows.Billiards3D.Landing.HeirPartitionLattice

/-! # Uniform control of the projected tangent vector -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

/-- Projection parameters.
Store the rotated coordinate vector, plane normal, velocity, flight time and curvature. -/
abbrev Data := E3 × E3 × E3 × ℝ × End3

/-- Admissible projection parameters. -/
def box (P : Params) (h : ℝ) : Set Data :=
  ((closedBall 0 1) ×ˢ (closedBall 0 1) ×ˢ (closedBall 0 1) ×ˢ
    (Icc 0 (2*h)) ×ˢ (closedBall 0 P.Z)) ∩ {x | 7/8 ≤ ⟪x.2.2.1,x.2.1⟫}

/-- Projected displacement.
First recover a vector tangent to the original front, then transport it
and remove its normal component along the velocity. -/
def imageVector (x : Data) :=
  let n := x.2.1
  let p := x.2.2.1
  let v := x.1 - (⟪p,x.1⟫ / ⟪p,n⟫) • n
  let y := v + x.2.2.2.1 • x.2.2.2.2 v
  y - (⟪y,n⟫ / ⟪p,n⟫) • p

attribute [local fun_prop] ContDiffAt.inner

/-- A uniform bound and variation estimate. -/
theorem bounds (P : Params) (h : ℝ) :
    ∃ C > 0, (∀ x ∈ box P h, ‖imageVector x‖ ≤ C) ∧ ∀ x ∈ box P h, ∀ y ∈ box P h,
      ‖imageVector x - imageVector y‖ ≤ C * ‖x-y‖ := by
  have hc : IsCompact (box P h) :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))))).inter_right
        (isClosed_le continuous_const (by fun_prop))
  have hs (x) (hx : x ∈ box P h) : ContDiffAt ℝ 1 imageVector x := by
    have hn : ⟪x.2.2.1,x.2.1⟫ ≠ 0 := by linarith [show 7/8 ≤ ⟪x.2.2.1,x.2.1⟫ from hx.2]
    unfold imageVector
    dsimp only
    fun_prop (disch := assumption)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn imageVector (box P h) from fun x hx => (hs x hx).continuousAt.continuousWithinAt)
  obtain ⟨C,hC,hb⟩ := Reflection.bounded_variation hc hs
  refine ⟨max B (C+1),lt_of_lt_of_le (by linarith : 0 < C+1) (le_max_right _ _),
    fun x hx => (hB x hx).trans (le_max_left _ _),?_⟩
  exact fun x hx y hy => (hb x hx y hy).trans
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      (norm_nonneg _))

end Flows.Billiards3D.Front.Rotation.Partition
