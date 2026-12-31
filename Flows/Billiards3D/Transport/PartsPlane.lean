import Flows.Billiards3D.Transport.PartsDecay
import Flows.Billiards3D.Rotation.RotationRegular

/-! # The tilted curvature on the transverse plane -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
namespace Transverse
variable {F : Plane} {g : E2 → E2} {a u s : E2}

/-- Projection along a tilted ray. -/
def along (F : Plane) (s : E2) :=
  dir F - (innerSL ℝ F.N).smulRight ((altitude s)⁻¹ • s)

/-- Curvature on the tilted plane section. -/
def curvature (F : Plane) (g : E2 → E2) (a u : E2) :=
  (fderiv ℝ (velocity F g a) u).comp (along F (slope g a u))

/-- The projection inverts the plane embedding. -/
theorem plane (F : Plane) (s v : E2) : along F s (F.E v) = v := by
  rw [along,sub_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    real_inner_comm,F.perp,zero_smul,sub_zero]
  apply ext_inner_right ℝ
  intro w
  rw [dir,ContinuousLinearMap.adjoint_inner_left]
  exact F.E.inner_map_map _ _

/-- Positive altitude. -/
theorem alt_pos (hs : s ∈ region) : 0 < altitude s :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (safe hs))

/-- The projection kills the ray. -/
theorem along_ray (F : Plane) (hs : s ∈ region) : along F s (lift F s) = 0 := by
  have h₁ : ⟪F.N,lift F s⟫ = altitude s := by
    rw [real_inner_comm,lift,inner_add_left,F.perp,real_inner_smul_left,
      real_inner_self_eq_norm_sq,F.unit]; ring
  rw [along,sub_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,h₁,
    smul_inv_smul₀ (alt_pos hs).ne']
  exact sub_eq_zero.mpr (project_lift F s)

/-- Oblique decomposition. -/
theorem split (F : Plane) (hs : s ∈ region) (w : E3) :
    w = F.E (along F s w) + (⟪F.N,w⟫*(altitude s)⁻¹) • lift F s := by
  rw [along,sub_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_smul,
    map_sub,map_smul,lift,smul_add,smul_smul,
    show ⟪F.N,w⟫*(altitude s)⁻¹*altitude s = ⟪w,F.N⟫ by
      rw [mul_assoc,inv_mul_cancel₀ (alt_pos hs).ne',mul_one,real_inner_comm]]
  convert decompose F w using 1
  abel

/-- The plane Hessian determines the quadratic form. -/
theorem dual (F : Plane) (hg : DifferentiableAt ℝ g u)
    (hs : ∀ᶠ x in 𝓝 u, slope g a x ∈ region) (v : E2) (w : E3) :
    ⟪fderiv ℝ (velocity F g a) u v,w⟫ = ⟪fderiv ℝ g u v,along F (slope g a u) w⟫ := by
  have h := (lift_deriv F hs.self_of_nhds).comp u (same_hessian hg a)
  have hd : DifferentiableAt ℝ (velocity F g a) u := h.differentiableAt
  have hp := unit_perp hd (hs.mono fun x hx => (unit F hx).1) v
  have he : fderiv ℝ (velocity F g a) u = _ := h.fderiv
  change ⟪_,lift F (slope g a u)⟫ = 0 at hp
  conv_lhs => rw [split F hs.self_of_nhds w,inner_add_right,real_inner_smul_right,hp,mul_zero,add_zero,he]
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.smulRight_apply,
    LinearIsometry.coe_toContinuousLinearMap,inner_add_left,F.E.inner_map_map,real_inner_smul_left,
    show ⟪F.N,F.E (along F (slope g a u) w)⟫ = 0 by rw [real_inner_comm,F.perp],mul_zero,add_zero]

end Transverse
end Flows.Billiards3D.Front.Rotation
