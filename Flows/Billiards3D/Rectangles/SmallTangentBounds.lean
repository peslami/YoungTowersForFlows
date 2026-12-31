import Flows.Billiards3D.Rectangles.SmallOblique
import Flows.Billiards3D.Rectangles.SmallCompressed

/-! # SmallTangentBounds -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Frame
variable (F G : Frame) {n : E3}

/-- The error of the corrected projection on any
chord is bounded by the normal component of that chord times
the reciprocal of the angle factor. -/
theorem tangent_error (hn : ⟪n,F.v⟫ ≠ 0) (hb : |⟪n,F.v⟫|⁻¹ ≤ H) (u : E3) :
    ‖F.tangent n (F.project u) - u‖ ≤ H * |⟪n,u⟫| := by
  rw [F.tangent_project hn,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    F.unit,mul_one,Real.norm_eq_abs,div_eq_mul_inv,abs_mul,abs_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

/-- Tangent bound. -/
theorem tangent_bound (hu : ‖n‖ = 1) (hb : |⟪n,F.v⟫|⁻¹ ≤ H) (x : Plane) :
    ‖F.tangent n x‖ ≤ (1+H)*‖x‖ := by
  rw [tangent_formula]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,F.unit,mul_one,Real.norm_eq_abs,div_eq_mul_inv,abs_mul,abs_inv,
    F.lift_norm,add_mul,one_mul]
  have h := abs_real_inner_le_norm n (F.lift x)
  rw [hu,one_mul,F.lift_norm] at h
  rw [mul_comm H]
  exact add_le_add le_rfl (mul_le_mul h hb (by positivity) (norm_nonneg _))

/-- Change bound. -/
theorem change_bound (hF : ⟪n,F.v⟫ ≠ 0) (hG : ⟪n,G.v⟫ ≠ 0)
    (hu : ‖n‖ = 1) (hb : |⟪n,F.v⟫|⁻¹ ≤ H) (x : Plane) :
    ‖F.changePlane G hF hG x‖ ≤ (1+H)*‖x‖ :=
  (G.norm_project _).trans (F.tangent_bound hu hb x)

/-- Change inverse. -/
theorem change_inverse (hF : ⟪n,F.v⟫ ≠ 0) (hG : ⟪n,G.v⟫ ≠ 0)
    (hu : ‖n‖ = 1) (hb : |⟪n,G.v⟫|⁻¹ ≤ H) (x : Plane) :
    ‖(F.changePlane G hF hG).symm x‖ ≤ (1+H)*‖x‖ :=
  (F.norm_project _).trans (G.tangent_bound hu hb x)

/-- Change error. -/
theorem change_error (hF : ⟪n,F.v⟫ ≠ 0) (hG : ⟪n,G.v⟫ ≠ 0)
    (hb : |⟪n,F.v⟫|⁻¹ ≤ H) (u : E3) :
    ‖F.changePlane G hF hG (F.project u) - G.project u‖ ≤ H*|⟪n,u⟫| := by
  change ‖G.project (F.tangent n (F.project u)) - G.project u‖ ≤ _
  rw [← map_sub]
  exact (G.norm_project _).trans (F.tangent_error hF hb u)

end Frame

end Flows.Billiards3D.Section
