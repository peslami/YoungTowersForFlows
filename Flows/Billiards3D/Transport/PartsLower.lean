import Flows.Billiards3D.Transport.PartsPlane

/-! # A positive lower curvature bound after free transport -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
namespace Transverse
variable {F : Plane} {g : E2 → E2} {a u s : E2}


open Angular
variable {P : Params} {ℓ : StdPair} {h : ℝ}

/-- A lower bound for free transport up to time 2h. -/
def lower (P : Params) (h : ℝ) := P.a / (2*(1+2*h*P.b⁻¹))^2

/-- Lower bound on the projection of plane vectors. -/
theorem project_lower (F : Plane) {p : E3} (hp : ‖p‖ = 1) (ha : ‖dir F p‖ ≤ 1/2)
    (w : E2) : ‖w‖ ≤ 2 * ‖F.E w-⟪F.E w,p⟫ • p‖ := by
  have ht : |⟪F.E w,p⟫| ≤ ‖w‖/2 := by
    rw [real_inner_comm,show ⟪p,F.E w⟫ = ⟪dir F p,w⟫ by
      rw [dir,ContinuousLinearMap.adjoint_inner_left]; rfl]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ha (norm_nonneg w)).trans (le_of_eq (by ring)))
  have he := norm_sub_norm_le (F.E w) (⟪F.E w,p⟫ • p)
  rw [F.E.norm_map,norm_smul,Real.norm_eq_abs,hp,mul_one] at he
  linarith

/-- Coercive free transport on the transverse plane. -/
theorem transport_lower (F : Plane) {p : E3} {t : ℝ} {B : Mat} (ht : t ∈ Icc 0 (2*h))
    (hp : ‖p‖ = 1) (ha : ‖dir F p‖ ≤ 1/2)
    (hs : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) (hz : B p = 0)
    (hn : ∀ v, 0 ≤ ⟪v,B v⟫) (hb : ∀ v, ‖B v‖ ≤ P.b⁻¹*‖v‖)
    (hk : ∀ v, ⟪v,p⟫ = 0 → P.a*‖v‖^2 ≤ ⟪v,B v⟫) (w : E2) :
    lower P h*‖w‖^2 ≤ ⟪F.E w,Uop t B (F.E w)⟫ := by
  have hi := isUnit_one_add_smul ht.1 hn
  let x := F.E w-⟪F.E w,p⟫ • p
  let y := res t B x
  have hperp : ⟪x,p⟫ = 0 := by
    unfold x
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hp]
    ring
  have hy := res_perp hi hs hz hperp
  have he : x = y + t • B y := by
    change x = (1+t • B : Mat) (Ring.inverse (1+t • B) x)
    change x = ((1+t • B : Mat) * Ring.inverse (1+t • B)) x
    rw [Ring.mul_inverse_cancel _ hi]
    rfl
  have h₁ : ‖w‖ ≤ (2*(1+2*h*P.b⁻¹))*‖y‖ := by
    have h₂ := norm_add_le y (t • B y)
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h₂
    have h₃ := mul_le_mul ht.2 (hb y) (norm_nonneg _) (ht.1.trans ht.2)
    have h₄ : ‖w‖ ≤ 2*‖x‖ := project_lower F hp ha w
    linarith
  have h₂ : ⟪x,Uop t B x⟫ = ⟪F.E w,Uop t B (F.E w)⟫ := by
    unfold x
    rw [map_sub,map_smul,Uop_apply_of_eq_zero hz,smul_zero,sub_zero,inner_sub_left,
      real_inner_smul_left,← Uop_symm hi hs p,Uop_apply_of_eq_zero hz,inner_zero_left,mul_zero,sub_zero]
  rw [← h₂,he,Uop_apply_add hi,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  refine le_trans ?_ ((hk y hy).trans (le_add_of_nonneg_right (mul_nonneg ht.1 (sq_nonneg _))))
  have hh : 0 ≤ h := by linarith [ht.1,ht.2]
  have hb' := P.b_pos
  rw [lower,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    P.a_pos.le).trans (le_of_eq (by ring))

end Transverse
end Flows.Billiards3D.Front.Rotation
