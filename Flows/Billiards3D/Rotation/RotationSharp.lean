import Flows.Billiards3D.Rotation.RotationNorm

/-! # Strict curvature margin for the initial cone -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

/-- Upper root for the stronger cone. -/
def upper (P : Params) := (1 + Real.sqrt (1-4*P.aplus*P.b))/(2*P.b)

/-- Nonnegative discriminant. -/
theorem discriminant (P : Params) : 0 ≤ 1-4*P.aplus*P.b := by
    linarith only [mul_le_mul_of_nonneg_right (P.aplus_le.trans P.a₀_le) P.b_pos.le,
      mul_le_mul_of_nonneg_left P.b_le P.χ_pos.le,
      mul_le_mul_of_nonneg_left P.τmin_le P.χ_pos.le,P.χ_mul,P.χ_pos]

/-- Strict separation of the two upper roots. -/
theorem upper_lt (P : Params) : upper P < P.Z := by
  have ha : P.a < P.aplus := P.a_le.trans_lt
    (mul_lt_of_lt_one_left P.aplus_pos (pow_lt_one₀ P.χ_pos.le P.χ_lt_one (by simp)))
  have hb : 0 < 2*P.b := by have := P.b_pos; positivity
  refine lt_of_lt_of_le ?_ P.Z_ge
  unfold upper
  apply div_lt_div_of_pos_right _ hb
  exact add_lt_add_right (Real.sqrt_lt_sqrt (discriminant P)
    (by linarith [mul_lt_mul_of_pos_right ha P.b_pos])) _

/-- Scalar consequence of the stronger cone. -/
theorem upper_bound (P : Params) {x y : ℝ} (hx : 0 ≤ x)
    (hc : P.aplus*x^2+P.b*y^2 ≤ x*y) : y ≤ upper P*x := by
  have hb := P.b_pos
  have hs : (2*P.b*y-x)^2 ≤ (Real.sqrt (1-4*P.aplus*P.b)*x)^2 := by
    rw [mul_pow,Real.sq_sqrt (discriminant P)]
    linarith only [mul_le_mul_of_nonneg_left hc hb.le]
  have hh := le_of_sq_le_sq hs (mul_nonneg (Real.sqrt_nonneg _) hx)
  rw [upper,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

namespace Surface

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Sharp curvature estimate. -/
theorem norm_sharp (hr : r ≤ L*d/4) (hy : y ∈ (disk O q z d r).D) :
    ‖(disk O q z d r).B y‖ ≤ upper P := by
  let W := (disk O q z d r).toStdGraph
  have hd : ContDiffAt ℝ 2 W.G y := a.chart_two ho (a.disk_mem ho hr hy)
  have h (v : E2) : ‖W.dvel y v‖ ≤ upper P * ‖W.dpos y v‖ := by
    have hc := (W.fderiv_phase_mem_infCone hd (isOpen_ball.mem_nhds hy) (a.disk_cone ho hr) v).2
    rw [(StdGraph.hasFDerivAt_phase hd).fderiv] at hc
    exact upper_bound P (norm_nonneg _) (hc.trans (real_inner_le_norm _ _))
  have hu : 0 ≤ upper P := by have := P.b_pos; unfold upper; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hu fun w => ?_
  have hx := h (projE (W.rot.symm (perp (W.vel y) w)))
  rw [← W.B_dpos,StdGraph.dpos_projE (inner_perp_left_self (W.norm_vel y) _)] at hx
  have he : W.B y (perp (W.vel y) w) = W.B y w := by
    rw [perp_apply,map_sub,map_smul,StdGraph.B_vel,smul_zero,sub_zero]
  rw [he] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (norm_perp_le (W.norm_vel y) _) hu)

/-- Sharp Hölder bound from position Lipschitz curvature. -/
theorem holder_sharp (hr : 0 < r) (hs : r ≤ L*d/4) {C : ℝ} (hl : 0 ≤ C)
    (hb : Lip C (disk O q z d r))
    (hz : upper P+C*(4*r)^(1-P.γ) ≤ P.Z) :
    (disk O q z d r).holderNorm P.γ (disk O q z d r).B ≤ ENNReal.ofReal P.Z := by
  refine (StdGraph.holderNorm_le_iff P.Z_pos.le).mpr
    ⟨_,_,by have := P.b_pos; unfold upper; positivity,by positivity,hz,fun _ hy => a.norm_sharp ho hs hy,?_⟩
  intro u hu v hv
  have hs (y) (hy : y ∈ (disk O q z d r).D) : ‖(disk O q z d r).pos y-q z‖ ≤ 2*r :=
    a.position_bound ho hs hy
  have hd : ‖(disk O q z d r).pos u-(disk O q z d r).pos v‖ ≤ 4*r := by
    have h := hs v hv
    rw [norm_sub_rev] at h
    linarith [hs u hu,norm_sub_le_norm_sub_add_norm_sub ((disk O q z d r).pos u) (q z) ((disk O q z d r).pos v)]
  refine (hb u hu v hv).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  rcases (norm_nonneg ((disk O q z d r).pos u-(disk O q z d r).pos v)).eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow h.le hd (by linarith [P.γ_lt] : 0 ≤ 1-P.γ))
    (Real.rpow_nonneg h.le P.γ))
  rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]


end Surface

end Flows.Billiards3D.Front.Rotation
