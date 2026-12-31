import Flows.Billiards3D.Rotation.RotationDerivative

/-! # Curvature estimates from the secant cone -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Surface

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- The chart of the round disk lies in the image. -/
theorem disk_mem (hr : r ≤ L*d/4) (hy : y ∈ (disk O q z d r).D) :
    y ∈ coord O q z '' ball z d :=
  a.cover ho (ball_subset_closedBall (ball_subset_ball hr hy))

/-- Cone on the recentered graph. -/
theorem disk_cone (hr : r ≤ L*d/4) :
    LocalCone P.aplus P.b (disk O q z d r).leaf := by
  have h : (disk O q z d r).leaf ⊆ (fun u => (q u,p u)) '' ball z d := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,(back_mem (a.disk_mem ho hr hy)).1,(a.chart_phase ho (a.disk_mem ho hr hy)).symm⟩
  exact ⟨fun _ hx _ hy => a.cone.1 _ (h hx) _ (h hy),
    fun _ hx _ hy => a.cone.2 _ (h hx) _ (h hy)⟩

/-- Curvature norm. -/
theorem norm_curvature (hr : r ≤ L*d/4) (hy : y ∈ (disk O q z d r).D) :
    ‖(disk O q z d r).B y‖ ≤ P.b⁻¹ := by
  let W := (disk O q z d r).toStdGraph
  have hd : ContDiffAt ℝ 2 W.G y := a.chart_two ho (a.disk_mem ho hr hy)
  have h (v : E2) : P.b*‖W.dvel y v‖ ≤ ‖W.dpos y v‖ := by
    have hc := (W.fderiv_phase_mem_infCone hd (isOpen_ball.mem_nhds hy) (a.disk_cone ho hr) v).2
    rw [(StdGraph.hasFDerivAt_phase hd).fderiv] at hc
    change P.aplus*‖W.dpos y v‖^2 + P.b*‖W.dvel y v‖^2 ≤ ⟪W.dpos y v,W.dvel y v⟫ at hc
    rcases (norm_nonneg (W.dvel y v)).eq_or_lt with h|h
    · rw [← h,mul_zero]; exact norm_nonneg _
    apply le_of_mul_le_mul_right _ h
    nlinarith [real_inner_le_norm (W.dpos y v) (W.dvel y v),
      mul_nonneg P.aplus_pos.le (sq_nonneg ‖W.dpos y v‖)]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr P.b_pos.le) fun w => ?_
  have hx := h (projE (W.rot.symm (perp (W.vel y) w)))
  rw [← W.B_dpos,StdGraph.dpos_projE (inner_perp_left_self (W.norm_vel y) _)] at hx
  have he : W.B y (perp (W.vel y) w) = W.B y w := by
    rw [perp_apply,map_sub,map_smul,StdGraph.B_vel,smul_zero,sub_zero]
  rw [he] at hx
  rw [le_inv_mul_iff₀ P.b_pos]
  exact hx.trans (norm_perp_le (W.norm_vel y) _)

/-- Hölder bound from position Lipschitz curvature. -/
theorem holder (hr : 0 < r) (hs : r ≤ L*d/4) {C : ℝ} (hl : 0 ≤ C)
    (hb : Lip C (disk O q z d r))
    (hz : P.b⁻¹+C*(4*r)^(1-P.γ) ≤ P.Z) :
    (disk O q z d r).holderNorm P.γ (disk O q z d r).B ≤ ENNReal.ofReal P.Z := by
  refine (StdGraph.holderNorm_le_iff P.Z_pos.le).mpr
    ⟨_,_,inv_nonneg.mpr P.b_pos.le,by positivity,hz,fun _ hy => a.norm_curvature ho hs hy,?_⟩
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
