import Flows.Billiards3D.Rectangles.SmallAxis

/-! # SmallLipschitz -/

open Billiard3D Real Set Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

namespace Frame
variable (F : Frame) {x y : E3} {r : ℝ}

/-- Project le. -/
theorem project_le (x y : E3) : dist (F.project x) (F.project y) ≤ dist x y := by
  rw [dist_eq_norm,← map_sub,project_norm,dist_eq_norm]
  exact transverse.norm_le _ F.unit

/-- The inverse projection has Lipschitz constant
three on the cap, independent of its radius. -/
theorem reverse (hr : 0 < r) (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hp : r/2 ≤ ⟪F.v,x⟫) (hq : r/2 ≤ ⟪F.v,y⟫) :
    dist x y ≤ 3*dist (F.project x) (F.project y) := by
  have h := F.axis_bound hr hx hy hp hq
  have ha : x-y = F.lift (F.project x - F.project y) + (⟪F.v,x⟫ - ⟪F.v,y⟫) • F.v := by
    rw [← map_sub,lift_project,transverse,inner_sub_right,sub_add_cancel]
  rw [dist_eq_norm x y,ha]
  apply (norm_add_le _ _).trans
  rw [lift_norm,norm_smul,F.unit,mul_one,Real.norm_eq_abs,← dist_eq_norm]
  linarith only [h]

end Frame
end Flows.Billiards3D.Section
