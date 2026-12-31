import Flows.Billiards3D.Rotation.RotationArea

/-! # Uniform inverse Jacobian estimates on the full chart image -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Surface

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

omit ho in
/-- Coordinate differential. -/
theorem dcoord (hu : u ∈ ball z d) (w : E2) :
    fderiv ℝ (coord O q z) u w = projE (O.symm (fderiv ℝ q u w)) := by
  have hd := projE.hasFDerivAt.comp u (O.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u
    (((a.smooth u hu).1.differentiableAt one_ne_zero).hasFDerivAt.sub_const (q z)))
  rw [show fderiv ℝ (coord O q z) u = _ from hd.fderiv]
  rfl

/-- Jacobian of the inverse coordinate. -/
theorem jacobian {C : ℝ} (hc : 0 < C)
    (hb : ∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ C)
    (hl : ∀ x ∈ ball z d, ∀ y ∈ ball z d, ‖fderiv ℝ q x-fderiv ℝ q y‖ ≤ C*‖x-y‖) :
    let M := (L/2)⁻¹
    Weight (coord O q z '' ball z d) (jac (backCoord O q z d))
      (C⁻¹^2) (2*M^2) (4*M*(M*(C*M*M))) := by
  intro M
  let c := coord O q z
  let Y := backCoord O q z d
  let S := c '' ball z d
  have hL := half_pos a.lower
  have hm : 0 < M := inv_pos.mpr hL
  have hd (x) (hx : x ∈ ball z d) : DifferentiableAt ℝ c x :=
    (a.chart_smooth hx).differentiableAt one_ne_zero
  have hy (y) (he : y ∈ S) : DifferentiableAt ℝ Y y :=
    ((a.inverse ho).2.2 _ he).differentiableAt one_ne_zero
  have H (x) (hx : x ∈ ball z d) (w : E2) : L/2*‖w‖ ≤ ‖fderiv ℝ c x w‖ :=
    le_norm_fderiv (hd x hx).hasFDerivAt
      ((isOpen_ball.eventually_mem hx).mono (a.expansion ho x hx)) w
  have hi (y) (he : y ∈ S) : fderiv ℝ c (Y y) * fderiv ℝ Y y = 1 := by
    have h : id =ᶠ[𝓝 y] c ∘ Y :=
      ((a.inverse ho).2.1.eventually_mem he).mono fun _ hx => (back_mem hx).2.symm
    exact ((((hd _ (back_mem he).1).hasFDerivAt.comp y (hy y he).hasFDerivAt).congr_of_eventuallyEq
      h).unique (hasFDerivAt_id _))
  have hM (x) (hx : x ∈ S) (w : E2) (hw : ‖w‖ = 1) : ‖fderiv ℝ Y x w‖ ≤ M := by
    have hh := H _ (back_mem hx).1 (fderiv ℝ Y x w)
    change _ ≤ ‖(fderiv ℝ c (Y x) * fderiv ℝ Y x) w‖ at hh
    rw [hi x hx,one_apply_eq_self,hw] at hh
    exact (le_inv_mul_iff₀ hL |>.mpr hh).trans_eq (mul_one _)
  constructor
  · intro x hx
    apply det_lower (hy x hx) hc
    filter_upwards [(a.inverse ho).2.1.eventually_mem hx] with y hy
    have hh (u) (hu : u ∈ ball z d) : ‖fderiv ℝ c u‖ ≤ C := by
      apply ContinuousLinearMap.opNorm_le_bound _ hc.le
      intro w
      unfold c
      rw [a.dcoord hu]
      exact (norm_projE_le _).trans ((O.symm.norm_map _).le.trans
        (((fderiv ℝ q u).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hb u hu) (norm_nonneg _))))
    have H' := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hd hh
      (back_mem hx).1 (back_mem hy).1
    change ‖c (Y y)-c (Y x)‖ ≤ _ at H'
    rwa [show c (Y y) = y from (back_mem hy).2,show c (Y x) = x from (back_mem hx).2] at H'
  · exact fun x hx => (det_bounds (hM x hx) (hM x hx) (D := 0) (by simp)).1
  · intro x hx y hy
    rw [mul_assoc (4*M)]
    apply (det_bounds (hM x hx) (hM y hy) ?_).2
    intro w hw
    have he : ‖Y y-Y x‖ ≤ M*‖x-y‖ := by
      rw [norm_sub_rev x y,show M = (L/2)⁻¹ from rfl,le_inv_mul_iff₀ hL]
      have HH := a.expansion ho _ (back_mem hx).1 _ (back_mem hy).1
      rwa [(back_mem hx).2,(back_mem hy).2] at HH
    have hdiff (v : E2) :
        ‖(fderiv ℝ c (Y y)-fderiv ℝ c (Y x)) v‖ ≤ C*(M*‖x-y‖)*‖v‖ := by
      unfold c Y
      rw [sub_apply,a.dcoord (back_mem hy).1,a.dcoord (back_mem hx).1,← map_sub,← map_sub]
      refine (norm_projE_le _).trans ((O.symm.norm_map _).le.trans ?_)
      rw [← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hl _ (back_mem hy).1 _ (back_mem hx).1).trans (mul_le_mul_of_nonneg_left he hc.le))
        (norm_nonneg _))
    refine (inverse_lip (hi x hx) (hi y hy) hL (H _ (back_mem hx).1) (H _ (back_mem hy).1)
      hdiff w).trans ?_
    rw [hw]
    unfold M
    exact le_of_eq (by ring)

end Surface

end Flows.Billiards3D.Front.Rotation
