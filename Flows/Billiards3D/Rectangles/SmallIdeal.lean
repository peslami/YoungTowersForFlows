import Flows.Billiards3D.Rectangles.SmallAffine
import Flows.Billiards3D.Rectangles.SmallQuadratic
import Flows.Billiards3D.Rectangles.SmallPerpendicular

/-! # SmallIdeal -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Angles
variable {F : PairFrame} {z : Orbit T} (h : Angles F z)

variable (hT : T.FiniteHorizon) (d : Control T)

/-- The two linearized components of a chord
with a prescribed curvature operator. -/
def model (z : Orbit T) (B : Op) (x : E3) : Coordinates :=
  ((axis z).project x,(axis z).project (B (transverse (z.v 0) x)))

/-- Gap vector. -/
def gapVector (z : Orbit T) (x : E3) :=
  (unstable z 0 - stable z 0) (transverse (z.v 0) x)

/-- In the split coordinates the two curvature
graphs are precisely the coordinate planes. -/
theorem model_unstable (x : E3) :
    (Split.atCollision hT d (axis z) z).transform (model z (unstable z 0) x) =
      ((axis z).project x,0) := by
  let A := Split.atCollision hT d (axis z) z
  let p := model z (unstable z 0) x
  have he : A.second p = 0 := by
    change (Split.atCollision hT d (axis z) z).U ((axis z).project x) -
      (axis z).project (unstable z 0 (transverse (z.v 0) x)) = 0
    rw [Split.unstable_apply,Frame.lift_project]
    exact sub_self _
  change (p.1 - A.D.symm (A.second p),A.second p) = _
  rw [he,map_zero,sub_zero]
  rfl

/-- Model stable. -/
theorem model_stable (x : E3) :
    (Split.atCollision hT d (axis z) z).transform (model z (stable z 0) x) =
      (0,(axis z).project (gapVector z x)) := by
  let A := Split.atCollision hT d (axis z) z
  let p := model z (stable z 0) x
  have ht : A.D p.1 = (axis z).project (gapVector z x) := by
    change (Split.atCollision hT d (axis z) z).D ((axis z).project x) = _
    rw [Split.gap_apply,Frame.lift_project]
    rfl
  have he : A.second p = A.D p.1 := by
    rw [ht]
    change (Split.atCollision hT d (axis z) z).U ((axis z).project x) -
      (axis z).project (stable z 0 (transverse (z.v 0) x)) = _
    rw [Split.unstable_apply,Frame.lift_project,gapVector,sub_apply,map_sub]
    rfl
  change (p.1 - A.D.symm (A.second p),A.second p) = _
  rw [he,LinearEquiv.symm_apply_apply,sub_self,ht]

include d in
/-- Lift gap. -/
theorem lift_gap (x : E3) :
    (axis z).lift ((axis z).project (gapVector z x)) = gapVector z x := by
  obtain ⟨hu,hs⟩ := transverse_limits d z (x := transverse (z.v 0) x) ((axis z).perp x)
  have he : ⟪(axis z).v,gapVector z x⟫ = 0 := by
    change ⟪z.v 0,gapVector z x⟫ = 0
    rw [gapVector,sub_apply,inner_sub_right,hu,hs,sub_zero]
  rw [Frame.lift_project,transverse,he,zero_smul,sub_zero]

end Angles

end Flows.Billiards3D.Section
