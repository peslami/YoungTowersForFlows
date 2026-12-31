import Flows.Billiards3D.Rectangles.SmallCap

/-! # SmallAxis -/

open Billiard3D Real Set Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

namespace Frame
variable (F : Frame) {x y : E3} {r : ℝ}

/-- On the cap of height at most half the radius
the difference in axial coordinates is bounded by twice the
distance in the projection. -/
theorem axis_bound (hr : 0 < r) (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hp : r/2 ≤ ⟪F.v,x⟫) (hq : r/2 ≤ ⟪F.v,y⟫) :
    |⟪F.v,x⟫ - ⟪F.v,y⟫| ≤ 2 * dist (F.project x) (F.project y) := by
  have he : (⟪F.v,x⟫ - ⟪F.v,y⟫)*(⟪F.v,x⟫ + ⟪F.v,y⟫) =
      (‖F.project y‖-‖F.project x‖)*(‖F.project y‖+‖F.project x‖) := by
    have h₁ := F.pythagoras x
    have h₂ := F.pythagoras y
    rw [hx] at h₁
    rw [hy] at h₂
    nlinarith only [h₁,h₂]
  have hx' : ‖F.project x‖ ≤ r := by
    rw [project_norm,← hx]
    exact transverse.norm_le _ F.unit
  have hy' : ‖F.project y‖ ≤ r := by
    rw [project_norm,← hy]
    exact transverse.norm_le _ F.unit
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ |⟪F.v,x⟫ - ⟪F.v,y⟫| * (⟪F.v,x⟫ + ⟪F.v,y⟫) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp,hq]) (abs_nonneg _)
    _ = |‖F.project y‖-‖F.project x‖| * (‖F.project y‖+‖F.project x‖) := by
      have h := congrArg abs he
      rwa [abs_mul,abs_of_nonneg (by linarith only [hp,hq,hr] : 0 ≤ ⟪F.v,x⟫ + ⟪F.v,y⟫),
        abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖F.project y‖+‖F.project x‖)] at h
    _ ≤ dist (F.project x) (F.project y) * (2*r) := by
      rw [abs_sub_comm,dist_eq_norm]
      exact mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith only [hx',hy'])
        (by positivity) (norm_nonneg _)
    _ = _ := by ring

end Frame
end Flows.Billiards3D.Section
