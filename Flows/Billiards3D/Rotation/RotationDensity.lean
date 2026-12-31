import Flows.Billiards3D.Rotation.RotationJacobian

/-! # Exact transfer of normalized plane area to a graph -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3}

/-- Patch. -/
def patch (O : E3 ≃ₗᵢ[ℝ] E3) (q : E2 → E3) (z : E2) (d r : ℝ) : StdPair :=
  ⟨{graph O q z d r with D := coord O q z '' ball z r},
    fun x => jac (backCoord O q z d) x / volume.real (ball z r)⟩

namespace Surface
variable (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Plane integral. -/
theorem plane_integral (hd : r < d) (f : E2 → ℝ) :
    let m := patch O q z d r
    let Y := backCoord O q z d
    (∫ x in ball z r, f x) = ∫ x in m.D, jac Y x * f (Y x) := by
  intro m Y
  let c := coord O q z
  have hs : m.D ⊆ c '' ball z d := image_mono (ball_subset_ball hd.le)
  have hinj : InjOn Y m.D := by
    intro u hu v hv he
    exact (back_mem (hs hu)).2.symm.trans ((congrArg c he).trans (back_mem (hs hv)).2)
  have he : ball z r = Y '' m.D := by
    ext x
    constructor
    · intro hx
      exact ⟨c x,mem_image_of_mem c hx,a.back ho (ball_subset_ball hd.le hx)⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact (show Y (c u) = u from a.back ho (ball_subset_ball hd.le hu)).symm ▸ hu
  have hm : IsOpen m.D := (a.chartHomeo ho).isOpen_image_of_subset_source
    isOpen_ball (ball_subset_ball hd.le)
  conv_lhs => rw [he]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm.measurableSet
    (fun x hx => (((a.inverse ho).2.2 x (hs hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    hinj]
  simp only [jac,smul_eq_mul]
  rfl

/-- Normalized plane. -/
theorem normalized_plane (hd : r < d) (f : E2 → ℝ) :
    let m := patch O q z d r
    let Y := backCoord O q z d
    (∫ x in m.D, m.ρ x * f (Y x)) = (∫ y in ball z r, f y) / volume.real (ball z r) := by
  intro m Y
  have hm : IsOpen m.D := (a.chartHomeo ho).isOpen_image_of_subset_source
    isOpen_ball (ball_subset_ball hd.le)
  rw [a.plane_integral ho hd f,← integral_div]
  apply setIntegral_congr_fun hm.measurableSet
  intro x _
  exact div_mul_eq_mul_div _ _ _

/-- Density. -/
theorem density {A B C R : ℝ} (hr : 0 < r) (hd : r < d)
    (w : Weight (coord O q z '' ball z d) (jac (backCoord O q z d)) A B C)
    (ha : 0 < A) (hl : 0 ≤ C) (hc : C*(2*R)^(1-P.γ) ≤ P.c*A)
    (hb : coord O q z '' ball z r ⊆ ball 0 R) :
    (patch O q z d r).ρ ∈ P.densities (patch O q z d r).toStdGraph := by
  let m := patch O q z d r
  let f := jac (backCoord O q z d)
  let V := volume.real (ball z r)
  have hv : 0 < V := by unfold V; rw [volume_real_ball z hr]; positivity
  have hs : m.D ⊆ coord O q z '' ball z d := image_mono (ball_subset_ball hd.le)
  have hf : LipschitzOnWith ⟨C,hl⟩ f m.D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    exact w.lip x (hs hx) y (hs hy)
  change (fun x => f x/V) ∈ P.densities m.toStdGraph
  refine ⟨hf.continuousOn.div_const V,fun x hx => div_pos (ha.trans_le (w.lower x (hs hx))) hv,?_,?_⟩
  · intro x hx y hy
    have hy' : 0 < f y := ha.trans_le (w.lower y (hs hy))
    rw [div_div_div_cancel_right₀ hv.ne',div_le_iff₀ hy']
    have hxy : ‖x-y‖ ≤ 2*R := by
      rw [← dist_eq_norm]
      linarith [mem_ball.mp (hb hx),mem_ball.mp (hb hy),dist_triangle x 0 y,dist_comm y 0]
    have hp : ‖x-y‖ ≤ (2*R)^(1-P.γ)*‖x-y‖^P.γ := by
      rcases (norm_nonneg (x-y)).eq_or_lt with he|he
      · rw [← he,Real.zero_rpow P.γ_pos.ne',mul_zero]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow he.le hxy (by linarith [P.γ_lt] : 0 ≤ 1-P.γ))
        (Real.rpow_nonneg he.le P.γ))
      rw [← Real.rpow_add he,sub_add_cancel,Real.rpow_one]
    have he := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (P.c*‖m.pos x-m.pos y‖^P.γ)) hy'.le
    have hk := Real.rpow_le_rpow (norm_nonneg _) (m.norm_sub_le_norm_pos_sub y x) P.γ_pos.le
    have h := (le_abs_self _).trans (w.lip x (hs hx) y (hs hy))
    apply le_trans _ he
    rw [add_mul,one_mul]
    apply sub_le_iff_le_add.mp
    refine (h.trans (mul_le_mul_of_nonneg_left hp hl)).trans ?_
    rw [← mul_assoc, mul_right_comm P.c]
    exact mul_le_mul (hc.trans (mul_le_mul_of_nonneg_left (w.lower y (hs hy)) P.c_pos.le)) hk
      (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg P.c_pos.le hy'.le)
  · rw [integral_div]
    have he := a.plane_integral ho hd (fun _ => 1)
    simp only [setIntegral_const,smul_eq_mul,mul_one] at he
    exact (div_eq_one_iff_eq hv.ne').mpr he.symm

end Surface

end Flows.Billiards3D.Front.Rotation
