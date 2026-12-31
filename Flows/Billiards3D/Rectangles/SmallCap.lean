import Flows.Billiards3D.Rectangles.SmallFrame

/-! # SmallCap -/

open Billiard3D Real Set Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

namespace Frame
variable (F : Frame) {x y : E3} {r : ℝ}

/-- Coordinates on a sphere centered at zero,
in the open region where the normal component is positive. -/
def graph (r : ℝ) (u : Plane) :=
  F.lift u + √(r^2 - ‖u‖^2) • F.v

/-- Continuous graph. -/
theorem continuous_graph (r : ℝ) : Continuous (F.graph r) := by
  have hl : Continuous F.lift := F.lift.continuous_of_finiteDimensional
  unfold graph
  fun_prop

/-- Project unit. -/
theorem project_unit : F.project F.v = 0 := by
  have h := F.project_norm F.v
  rw [transverse.self F.unit,norm_zero] at h
  exact norm_eq_zero.mp h

/-- Project graph. -/
theorem project_graph (r : ℝ) (u : Plane) : F.project (F.graph r u) = u := by
  rw [graph,map_add,project_lift,map_smul,project_unit,smul_zero,add_zero]

/-- Pythagoras. -/
theorem pythagoras (x : E3) : ‖F.project x‖^2 + ⟪F.v,x⟫^2 = ‖x‖^2 := by
  rw [project_norm,transverse,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    F.unit,Real.norm_eq_abs,mul_one,sq_abs,real_inner_comm F.v x]
  ring

/-- Axial. -/
theorem axial (r : ℝ) (u : Plane) :
    ⟪F.v,F.graph r u⟫ = √(r^2 - ‖u‖^2) := by
  rw [graph,inner_add_right,normal,real_inner_smul_right,real_inner_self_eq_norm_sq,F.unit]
  ring

/-- The open disk parametrizes the positive
hemisphere. The graph inverts projection at each point. -/
theorem graph_norm {u : Plane} (hu : ‖u‖ < r) : ‖F.graph r u‖ = r := by
  have hr := (norm_nonneg u).trans hu.le
  have hh := F.pythagoras (F.graph r u)
  rw [project_graph,axial,sq_sqrt (by nlinarith [norm_nonneg u])] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp (by linarith only [hh])

/-- Graph project. -/
theorem graph_project (hx : ‖x‖ = r) (hp : 0 ≤ ⟪F.v,x⟫) :
    F.graph r (F.project x) = x := by
  have hh := F.pythagoras x
  rw [hx] at hh
  rw [graph,show r^2 - ‖F.project x‖^2 = ⟪F.v,x⟫^2 by linarith only [hh],
    sqrt_sq hp,lift_project,transverse,sub_add_cancel]

/-- Interior. -/
theorem interior (hx : ‖x‖ = r) (hp : 0 < ⟪F.v,x⟫) :
    ‖F.project x‖ < r := by
  have hh := F.pythagoras x
  rw [hx] at hh
  exact (sq_lt_sq₀ (norm_nonneg _) (hx ▸ norm_nonneg x)).mp
    (by linarith only [hh,sq_pos_of_pos hp])

end Frame
end Flows.Billiards3D.Section
