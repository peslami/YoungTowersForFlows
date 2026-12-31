import Flows.Billiards3D.Rotation.RotationBound
import Billiard3D.Steps.ChildDomains

/-! # Exact images of plane disks in the recentered chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

/-- Admissibility of translated disks. -/
theorem good_ball (z : E2) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball z r) ∧ Admissible (ball z r) ∧ NoSlits (ball z r) := by
  let e := (Homeomorph.addLeft z).toOpenPartialHomeomorph
  have h : IsSimplyConnected (ball (0:E2) r) := by
    have := (convex_ball (0:E2) r).contractibleSpace ⟨0,mem_ball_self hr⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0:E2) r))
  have h₁ : ContDiffOn ℝ 1 e e.source :=
    (show ContDiff ℝ 1 (fun x : E2 => z+x) from contDiff_const.add contDiff_id).contDiffOn
  have h₂ : ContDiffOn ℝ 1 e.symm e.target :=
    (show ContDiff ℝ 1 (fun x : E2 => -z+x) from contDiff_const.add contDiff_id).contDiffOn
  have he : e '' ball 0 r = ball z r := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change dist (z+y) z < r
      simpa [dist_eq_norm] using hy
    · intro hx
      refine ⟨x-z,?_,?_⟩
      · simpa [dist_eq_norm] using hx
      · exact add_sub_cancel _ _
  rw [← he]
  exact good_image h (admissible_ball hr) (noSlits_ball hr) (subset_univ _) h₁ h₂

namespace Surface

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Local diffeomorphism of the disk. -/
def chartHomeo : OpenPartialHomeomorph E2 E2 where
  toFun := coord O q z
  invFun := backCoord O q z d
  source := ball z d
  target := coord O q z '' ball z d
  map_source' := fun _ hu => mem_image_of_mem _ hu
  map_target' := fun _ hy => (back_mem hy).1
  left_inv' := fun _ hu => a.back ho hu
  right_inv' := fun _ hy => (back_mem hy).2
  open_source := isOpen_ball
  open_target := (a.inverse ho).2.1
  continuousOn_toFun := fun _ hu => (a.chart_smooth hu).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hy =>
    ((a.inverse ho).2.2 _ hy).continuousAt.continuousWithinAt

/-- Exact image domain, including the no-slits condition. -/
theorem good_disk (hr : 0 < r) (hd : r < d) :
    let S := coord O q z '' ball z r
    IsSimplyConnected S ∧ Admissible S ∧ NoSlits S := by
  obtain ⟨hc,ha,hs⟩ := good_ball z hr
  exact good_image (e := a.chartHomeo ho) hc ha hs
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hd))
    (fun _ hu => (a.chart_smooth hu).contDiffWithinAt)
    (fun _ hy => ((a.inverse ho).2.2 _ hy).contDiffWithinAt)

end Surface

end Flows.Billiards3D.Front.Rotation
