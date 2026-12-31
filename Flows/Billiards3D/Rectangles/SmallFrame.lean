import Flows.Billiards3D.Geometry.Transverse
import Flows.Billiards3D.Rectangles.Statement

/-! # SmallFrame -/

open Billiard3D Real Set Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

/-- An orthonormal frame of the plane normal
to a specified unit vector. -/
structure Frame where
  v : E3
  unit : ‖v‖ = 1
  basis : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] Plane

namespace Frame

/-- Make. -/
def make (v : E3) (hv : ‖v‖ = 1) : Frame := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have h : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; exact zero_lt_one)
  exact ⟨v,hv,(OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 h).repr⟩

variable (F : Frame)

/-- The two coordinates of a transverse vector
determine its orthogonal projection in the ambient space. -/
theorem perp (x : E3) : ⟪F.v,transverse F.v x⟫ = 0 := by
  rw [transverse,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,F.unit]
  ring

/-- Lift. -/
def lift : Plane →ₗ[ℝ] E3 := (ℝ ∙ F.v)ᗮ.subtype.comp F.basis.symm.toLinearEquiv.toLinearMap

/-- Project. -/
def project : E3 →ₗ[ℝ] Plane where
  toFun x := F.basis ⟨transverse F.v x,mem_orthogonal_singleton_iff_inner_right.mpr (F.perp x)⟩
  map_add' x y := by
    rw [← map_add]
    exact congrArg F.basis (Subtype.ext (transverse.add x F.v y))
  map_smul' r x := by
    rw [RingHom.id_apply,← map_smul]
    exact congrArg F.basis (Subtype.ext (transverse.smul x F.v r))

/-- Normal. -/
theorem normal (x : Plane) : ⟪F.v,F.lift x⟫ = 0 :=
  mem_orthogonal_singleton_iff_inner_right.mp (F.basis.symm x).property

/-- Lift norm. -/
theorem lift_norm (x : Plane) : ‖F.lift x‖ = ‖x‖ := F.basis.symm.norm_map x

/-- Project norm. -/
theorem project_norm (x : E3) : ‖F.project x‖ = ‖transverse F.v x‖ :=
  F.basis.norm_map _

/-- Lift project. -/
theorem lift_project (x : E3) : F.lift (F.project x) = transverse F.v x :=
  congrArg Subtype.val (F.basis.symm_apply_apply _)

/-- Project lift. -/
theorem project_lift (x : Plane) : F.project (F.lift x) = x := by
  apply F.basis.symm.injective
  apply Subtype.ext
  change F.lift (F.project (F.lift x)) = F.lift x
  rw [lift_project,transverse,normal,zero_smul,sub_zero]

end Frame
end Flows.Billiards3D.Section
