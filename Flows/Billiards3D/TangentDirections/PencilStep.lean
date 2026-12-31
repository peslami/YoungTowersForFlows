import Flows.Billiards3D.Endpoints.Shots

/-! # Transverse gain across a prescribed strict collision -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

theorem orth (hp : ‖p‖ = 1) (q : E3) : ⟪perpOp p q,p⟫ = 0 := by
  rw [perpOp_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hp,
    real_inner_comm q p]
  ring

theorem perp_fixed (h : ⟪q,p⟫ = 0) : perpOp p q = q := by
  rw [perpOp_apply, real_inner_comm q p,h,zero_smul,sub_zero]

theorem perp_zero (hp : ‖p‖ = 1) : perpOp p p = 0 := by
  rw [perpOp_apply,real_inner_self_eq_norm_sq,hp,one_pow,one_smul,sub_self]

theorem reflected_gain (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hi : ⟪p,n⟫ < 0) (a : E3) :
    ‖perpOp (reflOp n p) (projOp n p a)‖ = ‖perpOp p a‖ := by
  have ht := reflOp_of_perp (inner_projOp_normal hi.ne a)
  have commute (x : E3) : perpOp (reflOp n p) (reflOp n x) = reflOp n (perpOp p x) := by
    rw [perpOp_apply,inner_reflOp_reflOp hn,perpOp_apply,map_sub,map_smul]
  rw [← ht,commute,norm_reflOp hn,projOp_apply,map_sub,map_smul,perp_zero hp,smul_zero,sub_zero]

theorem reflected_cone (hn : ‖n‖ = 1) (hi : ⟪p,n⟫ < 0) (hr : 0 < r)
    (hy : ⟪v.2,p⟫ = 0) (hq : 0 ≤ ⟪v.1,v.2⟫) (ht : 0 ≤ t) :
    ⟪dpOne r⁻¹ n p t v,reflOp n p⟫ = 0 ∧
    0 ≤ ⟪projOp n p (v.1+t • v.2),dpOne r⁻¹ n p t v⟫ := by
  have ho : ⟪reflOp n p,n⟫ ≠ 0 := by rw [inner_reflOp_normal hn]; exact neg_ne_zero.mpr hi.ne
  constructor
  · rw [dpOne,inner_add_left,inner_reflOp_reflOp hn,hy,real_inner_smul_left,
      inner_projAdjOp_left,projOp_self ho,inner_zero_right,mul_zero,add_zero]
  let a := projOp n p (v.1+t • v.2)
  have ha : ⟪a,n⟫ = 0 := inner_projOp_normal hi.ne _
  have hb : projOp n (reflOp n p) a = a := by rw [projOp_apply,ha,zero_div,zero_smul,sub_zero]
  change 0 ≤ ⟪a,_⟫
  rw [dpOne,inner_add_right,← inner_reflOp_left,reflOp_of_perp ha,real_inner_smul_right,
    real_inner_comm (projAdjOp _ _ _) a,inner_projAdjOp_left,hb]
  apply add_nonneg
  · unfold a
    rw [projOp_apply,inner_sub_left,real_inner_smul_left,real_inner_comm v.2 p,hy,mul_zero,
      sub_zero,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact add_nonneg hq (mul_nonneg ht (sq_nonneg _))
  · change 0 ≤ _ * ⟪curvOp _ n a,a⟫
    rw [curvOp_apply,real_inner_comm a n,ha,zero_smul,sub_zero,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg _))

theorem expanding (hy : ⟪v.2,p⟫ = 0) (hq : 0 ≤ ⟪v.1,v.2⟫) (ht : 0 ≤ t) :
    ‖perpOp p v.1‖ ≤ ‖perpOp p (v.1+t • v.2)‖ := by
  have h : ⟪perpOp p v.1,v.2⟫ = ⟪v.1,v.2⟫ := by
    rw [perpOp_apply,inner_sub_left,real_inner_smul_left,real_inner_comm v.2 p,hy,mul_zero,sub_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [map_add,map_smul,perp_fixed hy,norm_add_sq_real,real_inner_smul_right,h]
  nlinarith [mul_nonneg ht hq,sq_nonneg ‖t • v.2‖]

end Flows.Billiards3D.Section.Polygon.Pencil
end
