import Flows.Billiards3D.TangentDirections.Radial

/-! # Jacobian on the punctured cylindrical slab -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

namespace Radial
variable {p x : E3} {r : ℝ}

open ContinuousLinearMap
def proj (p : E3) := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ p).smulRight p
def deriv (p q : E3) (a b : ℝ) : E3 →L[ℝ] E3 :=
  (a • ContinuousLinearMap.id ℝ E3 + (innerSL ℝ p).smulRight ((1-a) • p)).comp
    (ContinuousLinearMap.id ℝ E3 + (innerSL ℝ q).smulRight (b • q))

theorem jac (hp : ‖p‖ = 1) (q : E3) (a b : ℝ) :
    (deriv p q a b).det = a^2 * (1+b*‖q‖^2) := by
  let A := a • ContinuousLinearMap.id ℝ E3 + (innerSL ℝ p).smulRight ((1-a) • p)
  let B := ContinuousLinearMap.id ℝ E3 + (innerSL ℝ q).smulRight (b • q)
  have hA : A.det = a^2 := by
    rw [det_rankTwo a ((1-a) • p) 0 p A (by intro v; simp [A])]
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,hp,inner_zero_left]
    ring
  have hB : B.det = 1+b*‖q‖^2 := by
    rw [det_rankTwo 1 (b • q) 0 q B (by intro v; simp [B])]
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_left]
    ring
  rw [← hA,← hB]
  exact LinearMap.det_comp (A : E3 →ₗ[ℝ] E3) (B : E3 →ₗ[ℝ] E3)

set_option maxHeartbeats 900000 in
theorem radial_deriv (hp : ‖p‖ = 1) (hs : 0 < s) (hr : s < r^2) (hx : x ∈ source p) :
    ∃ L : E3 →L[ℝ] E3, HasFDerivAt (stretch p r s) L x ∧ L.det = 2*s := by
  let q := perpOp p x
  let t := ‖q‖^2
  let d := r^2-s
  let a := factor p r s x
  let b := -d/(a^2*t^2)
  have ht : 0 < t := hx.2.1
  have hd : 0 < d := sub_pos.mpr hr
  have hf : 0 < t⁻¹*d + 2*s := by positivity
  have ha : 0 < a := sqrt_pos.mpr hf
  have ha' : a^2 = t⁻¹*d + 2*s := sq_sqrt hf.le
  refine ⟨deriv p q a b,?_,?_⟩
  · have h := (proj p).hasFDerivAt (x := x)
    have hi := (hasDerivAt_inv ht.ne').comp_hasFDerivAt x h.norm_sq
    have hdif := (((hi.mul_const d).add_const (2*s)).sqrt hf.ne').smul h
    have hsum := hdif.add ((innerSL ℝ p).smulRight p).hasFDerivAt
    convert hsum using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    have hqp : ⟪q,p⟫ = 0 := Pencil.orth hp x
    have hpq : ⟪p,q⟫ = 0 := by rw [real_inner_comm,hqp]
    simp only [deriv,comp_apply,add_apply,smul_apply,id_apply,smulRight_apply,innerSL_apply_apply,Function.comp_apply,two_smul]
    change a • (v + ⟪q,v⟫ • b • q) + ⟪p,v + ⟪q,v⟫ • b • q⟫ • (1-a) • p =
      a • (v - ⟪p,v⟫ • p) + ((1/(2*a)) * (d * (-(t^2)⁻¹ * (⟪q,v - ⟪p,v⟫ • p⟫ + ⟪q,v - ⟪p,v⟫ • p⟫)))) • q +
        ⟪p,v⟫ • p
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hpq,inner_sub_right,
      real_inner_smul_right,hqp]
    rw [← two_mul]
    have he : (1/(2*a)) * (d * (-(t^2)⁻¹ * (2 * (⟪q,v⟫ - ⟪p,v⟫ * 0)))) =
        a * ⟪q,v⟫ * b := by
      unfold b
      field_simp
      ring
    rw [he]
    module
  · rw [jac hp]
    change a^2 * (1+b*t) = _
    unfold b
    field_simp
    rw [ha']
    field_simp
    ring
end Radial
end Flows.Billiards3D.Section.Polygon
end
