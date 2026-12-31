import Flows.Billiards3D.FluxCharts.PencilChart

/-! # A bounded angular right inverse throughout a direction chart -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

open Curvature

theorem chart_ne (hp : ‖p‖ = 1) (hy : ⟪y,p⟫ = 0) : p+y ≠ 0 := by
  intro hz
  have h : ⟪p+y,p⟫ = 1 := by rw [inner_add_left,hy,real_inner_self_eq_norm_sq,hp]; norm_num
  rw [hz,inner_zero_left] at h
  exact zero_ne_one h

theorem chart_smooth (h : p+y ≠ 0) : ContDiffAt ℝ 1 (chart p) y := by
  have hd : ContDiffAt ℝ 1 (fun z => p+z) y := contDiffAt_const.add contDiffAt_id
  exact ((hd.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul hd

theorem chart_deriv (h : p+y ≠ 0) (v : E3) :
    ‖p+y‖ • fderiv ℝ (chart p) y v = perpOp (chart p y) v := by
  have ht := (direct_diff h).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_add p)
  change HasFDerivAt (chart p) _ y at ht
  rw [ht.fderiv]
  exact direct_deriv h v

theorem chart_inverse (hp : ‖p‖ = 1) (hy : ⟪y,p⟫ = 0) (hb : ‖y‖ ≤ 1)
    (hq : ‖q‖ = 1) (ho : ⟪q,chart p y⟫ = 0) :
    ∃ v, ⟪v,p⟫ = 0 ∧ ‖v‖ ≤ 6 ∧ fderiv ℝ (chart p) y v = q := by
  have h := chart_ne hp hy
  have hn := norm_pos_iff.mpr h
  have ht : ‖p+y‖ ≤ 2 := (norm_add_le p y).trans (by linarith)
  refine ⟨‖p+y‖ • (q - ⟪q,p⟫ • (p+y)),?_,?_,?_⟩
  · rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,inner_add_left,
      real_inner_self_eq_norm_sq,hp,hy]
    ring
  · have ha := abs_real_inner_le_norm q p
    rw [hq,hp,mul_one] at ha
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn]
    have hs := norm_sub_le q (⟪q,p⟫ • (p+y))
    rw [hq,norm_smul,Real.norm_eq_abs] at hs
    have hc := mul_le_mul ha ht (norm_nonneg _) zero_le_one
    exact (mul_le_mul ht hs (norm_nonneg _) (by norm_num)).trans (by linarith)
  · have hz : perpOp (chart p y) (p+y) = 0 := by
      calc
        _ = perpOp (chart p y) (‖p+y‖ • chart p y) :=
          congrArg (perpOp (chart p y)) (norm_direct (p+y)).symm
        _ = _ := by rw [map_smul,perp_zero (show ‖chart p y‖ = 1 from direct_norm h),smul_zero]
    rw [map_smul,chart_deriv h,map_sub,map_smul,hz,smul_zero,sub_zero,perp_fixed ho]

/-- Reverse outgoing state at the initial sphere in the past case. -/
def sign (b : Bool) (n : E3) : E3 →ₗ[ℝ] E3 :=
  if b then -reflOp n else LinearMap.id

theorem sign_norm (b : Bool) (hn : ‖n‖ = 1) (p : E3) : ‖sign b n p‖ = ‖p‖ := by
  cases b
  · rfl
  · change ‖-(reflOp n p)‖ = _
    rw [norm_neg,norm_reflOp hn]

theorem sign_twice (b : Bool) (hn : ‖n‖ = 1) (p : E3) : sign b n (sign b n p) = p := by
  cases b
  · rfl
  · change -(reflOp n (-(reflOp n p))) = p
    rw [map_neg,neg_neg,reflOp_reflOp hn]

theorem sign_adjoint (b : Bool) (n p y : E3) : ⟪sign b n p,y⟫ = ⟪p,sign b n y⟫ := by
  cases b
  · rfl
  · change ⟪-(reflOp n p),y⟫ = ⟪p,-(reflOp n y)⟫
    rw [inner_neg_left,inner_neg_right,inner_reflOp_left]

theorem sign_star (c : E3) (hr : 0 < r) (n p : E3) :
    (c+r • n,sign true n p) = starAt c r (c+r • n,p) := by
  unfold starAt
  rw [add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  change (_, -(p - (2 * ⟪p,n⟫) • n)) = _
  rw [neg_sub]

end Flows.Billiards3D.Section.Polygon.Pencil
end
