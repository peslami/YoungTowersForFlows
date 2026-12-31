import Flows.Billiards3D.Rotation.RotationNorm

/-! # Position Lipschitz curvature from first derivatives in the plane -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

/-- Comparison of two curvature operators.
Invert the first position derivative on its tangent plane. The
component in the first velocity direction only costs the angle. -/
theorem operator_gap {X Y A B : E2 →L[ℝ] E3} {K J : E3 →L[ℝ] E3}
    {p q : E3} {C L M d : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L) (hm : 0 ≤ M) (hd : 0 ≤ d)
    (hp : ‖p‖ = 1) (hk : K p = 0) (hj : J q = 0) (hJ : ‖J‖ ≤ M)
    (ha : ∀ v, K (X v) = A v) (hb : ∀ v, J (Y v) = B v)
    (hi : ∀ w, ∃ v, X v = perp p w ∧ ‖v‖ ≤ L*‖w‖)
    (hx : ‖X-Y‖ ≤ C*d) (hy : ‖A-B‖ ≤ C*d) (hz : ‖p-q‖ ≤ C*d) :
    ‖K-J‖ ≤ (L + M*(L+1))*C*d := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  obtain ⟨v,he,hv⟩ := hi w
  have h : (K-J) w = (A-B) v - J ((X-Y) v + ⟪p,w⟫ • (p-q)) := by
    simp only [sub_apply,← ha,← hb,he,perp_apply,
      map_sub,map_smul,map_add,hk,hj,smul_zero]
    abel_nf
  rw [h]
  have h₁ := ((X-Y).le_opNorm v).trans (mul_le_mul hx hv (norm_nonneg _) (by positivity))
  have h₂ := ((A-B).le_opNorm v).trans (mul_le_mul hy hv (norm_nonneg _) (by positivity))
  have h₃ : ‖⟪p,w⟫ • (p-q)‖ ≤ ‖w‖*(C*d) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (by rw [hp,one_mul])) hz
      (norm_nonneg _) (norm_nonneg _)
  refine (norm_sub_le _ _).trans (le_trans (add_le_add h₂ ((J.le_opNorm _).trans
    (mul_le_mul hJ ((norm_add_le _ _).trans (add_le_add h₁ h₃)) (norm_nonneg _) hm))) ?_)
  exact le_of_eq (by ring)

namespace Surface

variable {P : Params} {q p : E2 → E3} {z : E2} {d L r C : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Uniform position Lipschitz constant on every subdisk. -/
theorem disk_lip (hr : r ≤ L*d/4) (hc : 0 ≤ C)
    (hb : ∀ u ∈ ball z d, ∀ v ∈ ball z d,
      ‖fderiv ℝ q u - fderiv ℝ q v‖ ≤ C*‖u-v‖ ∧
      ‖fderiv ℝ p u - fderiv ℝ p v‖ ≤ C*‖u-v‖ ∧ ‖p u-p v‖ ≤ C*‖u-v‖) :
    Lip ((L⁻¹ + P.b⁻¹*(L⁻¹+1))*C*L⁻¹) (disk O q z d r) := by
  intro x hx y hy
  let m := disk O q z d r
  let u := backCoord O q z d x
  let v := backCoord O q z d y
  have hx' := a.disk_mem ho hr hx
  have hy' := a.disk_mem ho hr hy
  obtain ⟨hu,h₁⟩ := back_mem hx'
  obtain ⟨hv,h₂⟩ := back_mem hy'
  obtain ⟨h₃,h₄,h₅⟩ := hb u hu v hv
  have h₆ : m.vel x = p u := congrArg Prod.snd (a.chart_phase ho hx')
  have h₇ : m.vel y = p v := congrArg Prod.snd (a.chart_phase ho hy')
  have he : ‖m.vel x-m.vel y‖ ≤ C*‖u-v‖ := by rw [h₆,h₇]; exact h₅
  have hL := a.lower
  have hM := P.b_pos
  have h := operator_gap hc (inv_pos.mpr hL).le (inv_pos.mpr hM).le (norm_nonneg _)
    (m.norm_vel x) (m.B_vel x) (m.B_vel y) (a.norm_curvature ho hr hy)
    (fun w => by have H := a.curvature_eq ho r hu w; rw [h₁] at H; exact H)
    (fun w => by have H := a.curvature_eq ho r hv w; rw [h₂] at H; exact H)
    (a.preimage ho r hx') h₃ h₄ he
  refine h.trans ?_
  rw [mul_assoc _ L⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_inv_mul_iff₀ hL]
  have hq : m.pos x = q u := graph_pos hx'
  have hq' : m.pos y = q v := graph_pos hy'
  change L*‖u-v‖ ≤ ‖m.pos x-m.pos y‖
  rw [hq,hq']
  exact a.expand v hv u hu

end Surface

end Flows.Billiards3D.Front.Rotation
