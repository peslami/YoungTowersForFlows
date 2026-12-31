import Flows.Billiards3D.Rectangles.SmallCap
import Flows.Billiards3D.Geometry.Reverse

/-! # SmallCompressed -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Frame
variable (F : Frame)

/-- Inner lift. -/
theorem inner_lift (x y : Plane) : ⟪F.lift x,F.lift y⟫ = ⟪x,y⟫ :=
  F.basis.symm.inner_map_map x y

/-- Inner project. -/
theorem inner_project (x : Plane) (y : E3) : ⟪x,F.project y⟫ = ⟪F.lift x,y⟫ := by
  rw [← F.inner_lift,F.lift_project,transverse,inner_sub_right,real_inner_smul_right,
    real_inner_comm F.v (F.lift x),F.normal,mul_zero,sub_zero]

/-- Norm project. -/
theorem norm_project (y : E3) : ‖F.project y‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (F.pythagoras y)

/-- Matrix of the transverse part of a
collision operator in the orthonormal frame. -/
def compress (A : Op) : Plane →ₗ[ℝ] Plane :=
  F.project.comp (A.toLinearMap.comp F.lift)

/-- Compress apply. -/
theorem compress_apply (A : Op) (x : Plane) :
    F.compress A x = F.project (A (F.lift x)) := rfl

/-- Compress norm. -/
theorem compress_norm (A : Op) (x : Plane) : ‖F.compress A x‖ ≤ ‖A‖*‖x‖ := by
  rw [compress_apply]
  exact (F.norm_project _).trans ((A.le_opNorm _).trans_eq (by rw [lift_norm]))

/-- Compression to any plane preserves the lower
quadratic bound for the difference of curvatures. -/
theorem gap_bound (hT : T.FiniteHorizon) (d : Control T) (z : Orbit T) (x : Plane) :
    ‖x‖ ≤ bound d * ‖F.compress (unstable z 0 - stable z 0) x‖ := by
  have hp := bound_pos d
  have hu := (separation_limit hT d z 0 (F.lift x)).2.2
  rw [F.lift_norm,← F.inner_project,← F.compress_apply] at hu
  by_cases he : x = 0
  · rw [he,norm_zero]
    positivity
  have hx := norm_pos_iff.mpr he
  have hv := hu.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rw [sq,← mul_assoc,mul_comm ‖x‖ _] at hv
  have hw := (mul_le_mul_iff_left₀ hx).mp hv
  rw [← div_le_iff₀' hp,div_eq_inv_mul]
  linarith only [hw,show 0 ≤ (bound d)⁻¹ * ‖x‖ by positivity]

/-- Gap bijective. -/
theorem gap_bijective (hT : T.FiniteHorizon) (d : Control T) (z : Orbit T) :
    Function.Bijective (F.compress (unstable z 0 - stable z 0)) := by
  have hi : Function.Injective (F.compress (unstable z 0 - stable z 0)) := by
    intro x y he
    have h := F.gap_bound hT d z (x-y)
    rw [map_sub,he,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end Frame

end Flows.Billiards3D.Section
