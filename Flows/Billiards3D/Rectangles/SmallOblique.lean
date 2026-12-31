import Flows.Billiards3D.Rectangles.SmallCap

/-! # SmallOblique -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

namespace Frame
variable (F G : Frame) {n : E3}

/-- Lift in the reference frame and correct
along its axis until the vector is tangent at the new point. -/
def tangent (n : E3) : Plane →ₗ[ℝ] E3 where
  toFun x := F.lift x - (⟪n,F.lift x⟫ / ⟪n,F.v⟫) • F.v
  map_add' x y := by
    rw [map_add,inner_add_right,add_div,add_smul]
    abel
  map_smul' r x := by
    rw [map_smul,real_inner_smul_right,mul_div_assoc,mul_smul,RingHom.id_apply,smul_sub]

/-- Tangent formula. -/
theorem tangent_formula (x : Plane) : F.tangent n x =
    F.lift x - (⟪n,F.lift x⟫ / ⟪n,F.v⟫) • F.v := rfl

/-- The corrected vector is perpendicular to
the new normal and projection recovers the initial coordinates. -/
theorem tangent_normal (hn : ⟪n,F.v⟫ ≠ 0) (x : Plane) : ⟪n,F.tangent n x⟫ = 0 := by
  rw [tangent_formula,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hn,sub_self]

/-- Project tangent. -/
theorem project_tangent (n : E3) (x : Plane) : F.project (F.tangent n x) = x := by
  rw [tangent_formula,map_sub,project_lift,map_smul,project_unit,smul_zero,sub_zero]

/-- Tangent project. -/
theorem tangent_project (hn : ⟪n,F.v⟫ ≠ 0) (u : E3) :
    F.tangent n (F.project u) = u - (⟪n,u⟫ / ⟪n,F.v⟫) • F.v := by
  rw [tangent_formula,lift_project,transverse,inner_sub_right,real_inner_smul_right,
    sub_div,mul_div_cancel_right₀ _ hn,sub_smul]
  abel

/-- Exact tangent. -/
theorem exact_tangent (hn : ⟪n,F.v⟫ ≠ 0) {u : E3} (hu : ⟪n,u⟫ = 0) :
    F.tangent n (F.project u) = u := by
  rw [F.tangent_project hn,hu,zero_div,zero_smul,sub_zero]

/-- Read the tangent vector in a second
frame. The reverse change uses the same tangent plane. -/
def changePlane (hF : ⟪n,F.v⟫ ≠ 0) (hG : ⟪n,G.v⟫ ≠ 0) : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap (G.project.comp (F.tangent n)) (F.project.comp (G.tangent n))
    (by
      ext1 x
      simp only [LinearMap.comp_apply,LinearMap.id_apply]
      rw [F.exact_tangent hF (G.tangent_normal hG x),G.project_tangent])
    (by
      ext1 x
      simp only [LinearMap.comp_apply,LinearMap.id_apply]
      rw [G.exact_tangent hG (F.tangent_normal hF x),F.project_tangent])

end Frame

end Flows.Billiards3D.Section
