module

public import Flows.Anosov.Geometry.HeightsRoutes
public import Flows.Anosov.Geometry.CircuitFundamental
public import Flows.Anosov.Plante.CircuitLine

/-! # Heights over an adapted disk -/

@[expose] public section
open Manifold Bundle Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow
open Circulation
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

/-- Height data.
Specify the reference coordinates and initial height over the rectangle of the adapted chart. -/
structure Heights (A : Flow M) (b : Chart M) where
  adapted : A.Adapted b
  I : Set ℝ
  J : Set ℝ
  first : OrdConnected I
  second : OrdConnected J
  target : ∀ u ∈ I ×ˢ J, (u,(0:ℝ)) ∈ b.target
  a : ℝ
  d : ℝ
  h : ℝ
  ha : a ∈ I
  hd : d ∈ J
  start : ((a,d),h) ∈ b.target

section
open Heights
variable (R : Heights A b) (x y : ℝ) (p : M)

/-- Regularity of coefficients.
Use regularity of the adapted chart on the disk. -/
theorem Heights.regular : (A.coefficients b).Regular R.I R.J :=
  (R.adapted.continuous_coefficients R.target).regular R.first R.second

/-- Unstable origin time.
Read the route ending along the strong unstable direction. -/
def Heights.u := (A.coefficients b).unstableOrigin R.a R.d R.h x y
/-- Stable origin time.
Read the route ending along the strong stable direction. -/
def Heights.s := (A.coefficients b).stableOrigin R.a R.d R.h x y

/-- Unstable origin.
Flow from the disk by the unstable origin time. -/
def Heights.oU := A.act (R.u x y) (disk b (x,y))
/-- Stable origin.
Flow from the disk by the stable origin time. -/
def Heights.oS := A.act (R.s x y) (disk b (x,y))
/-- Unstable height.
Subtract the unstable origin time from the chart height. -/
def Heights.unstableHeight := (b p).2 - R.u (b p).1.1 (b p).1.2
/-- Stable height.
Subtract the stable origin time from the chart height. -/
def Heights.stableHeight := (b p).2 - R.s (b p).1.1 (b p).1.2
/-- Displacement function.
Use the reference circuit time in the adapted chart. -/
def Heights.D := (A.coefficients b).D R.a R.d x y

/-- Recovery of a point.
Apply either relative height to its corresponding origin. -/
theorem Heights.recover (hp : p ∈ b.source) :
    A.act (R.unstableHeight p) (R.oU (b p).1.1 (b p).1.2) = p ∧
    A.act (R.stableHeight p) (R.oS (b p).1.1 (b p).1.2) = p := by
  have he : A.act (b p).2 (disk b (b p).1) = p :=
    (R.adapted.2.2.2.1 _ _ (b.map_source hp)).symm.trans (b.left_inv hp)
  simp only [unstableHeight,stableHeight,oU,oS,A.add,sub_add_cancel,Prod.mk.eta,he,and_self]

/-- Translation between origins.
Use the circuit time as the signed flow time. -/
theorem Heights.origins : R.oS x y = A.act (R.D x y) (R.oU x y) := by
  unfold oS oU s D u
  rw [A.add,Form.difference,add_comm]

/-- Relation between the heights.
Subtract the reference circuit time from the unstable height. -/
theorem Heights.relation :
    R.stableHeight p = R.unstableHeight p - R.D (b p).1.1 (b p).1.2 := by
  unfold stableHeight unstableHeight s D u
  rw [Form.difference,sub_add_eq_sub_sub]

variable {x y} {x' v : ℝ}

/-- Temporal displacement in the chart.
Express a general circuit by differences of the reference function. -/
theorem Heights.TD (hx : x ∈ R.I) (hx' : x' ∈ R.I) (hy : y ∈ R.J) (hv : v ∈ R.J) :
    (A.coefficients b).time x x' y v =
      (R.D x' v - R.D x' y) - (R.D x v - R.D x y) :=
  R.regular.TD R.ha R.hd hx hx' hy hv

end
end Flows.Anosov.Flow
