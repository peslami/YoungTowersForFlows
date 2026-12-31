import Flows.Billiards3D.TangentDirections.PencilRank

/-! # Uniform differential bound at a first or subsequent tangent contact -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

variable {w : Walls} {c : E3}

def variation (p u : E3) : E3 →ₗ[ℝ] (E3 × E3) where
  toFun y := ((-⟪u,y⟫) • p,y)
  map_add' := by intros; rw [inner_add_right,neg_add,add_smul]; rfl
  map_smul' := by intros; rw [real_inner_smul_right,← mul_neg,mul_smul]; rfl

/-- The variation for u = 0 fixes the initial position. When u is the radial
vector at an earlier tangency the position varies along the initial line. -/
theorem Regular.gradient (h : Regular l w x) (hl : 0 < l) (hx : ‖x.2‖ = 1)
    (ht : l ≤ -tanS c (route w x)) (hr : 0 < r) (hg : tanH c r (route w x) = 0)
    (u : E3) :
    ∃ y : E3, ⟪y,x.2⟫ = 0 ∧ ‖y‖ = 1 ∧
      2*l*r ≤ fderiv ℝ (tanH c r ∘ route w) x (variation x.2 u y) := by
  let b := route w x
  let t := -tanS c b
  let d := fderiv ℝ (route w) x
  let A : E3 →ₗ[ℝ] E3 := {
    toFun z := (d (variation x.2 u z)).1+t • (d (variation x.2 u z)).2
    map_add' := by intros; rw [map_add,map_add,Prod.fst_add,Prod.snd_add,smul_add]; abel
    map_smul' := by intros; rw [map_smul,map_smul,Prod.smul_fst,Prod.smul_snd,smul_comm t, smul_add]; rfl }
  have hb := h.speed hx
  have hA (z : E3) (hz : ⟪z,x.2⟫ = 0) : l * ‖z‖ ≤ ‖perpOp b.2 (A z)‖ :=
    h.gain hl.le hx ht hz (-⟪u,z⟫)
  obtain ⟨z,hz,he,hb'⟩ := transverse_onto hb hl A hA (foot_perp hb c)
  have hn : ‖tanPerp c b‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    exact sub_eq_zero.mp hg
  rw [hn] at hb'
  have hp : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro h0
    rw [h0,map_zero,map_zero] at he
    rw [← he,norm_zero] at hn
    exact hr.ne hn
  have hd : fderiv ℝ (tanH c r ∘ route w) x (variation x.2 u z) = 2*r^2 := by
    have hu := signed_deriv hb c r (d (variation x.2 u z))
    rw [fderiv_comp _ hu.1 h.diff,ContinuousLinearMap.comp_apply,hu.2]
    change 2 * ⟪tanPerp c b,perpOp b.2 (A z)⟫ = _
    rw [he,real_inner_self_eq_norm_sq,hn]
  refine ⟨‖z‖⁻¹ • z,by rw [real_inner_smul_left,hz,mul_zero],
    by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'],?_⟩
  rw [map_smul,map_smul,hd,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hp]
  calc
    _ = (2*r)*(l*‖z‖) := by ring
    _ ≤ (2*r)*r := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

theorem Regular.angular (h : Regular l w x) (hl : 0 < l) (hx : ‖x.2‖ = 1)
    (ht : l ≤ -tanS c (route w x)) (hr : 0 < r) (hg : tanH c r (route w x) = 0) :
    ∃ y : E3, ⟪y,x.2⟫ = 0 ∧ ‖y‖ = 1 ∧
      2*l*r ≤ fderiv ℝ (tanH c r ∘ route w) x (0,y) := by
  obtain ⟨y,hy,hn,hd⟩ := h.gradient hl hx ht hr hg 0
  have he : variation x.2 0 y = (0,y) := by
    change ((-⟪(0:E3),y⟫) • x.2,y) = _
    simp
  rw [he] at hd
  exact ⟨y,hy,hn,hd⟩

end Flows.Billiards3D.Section.Polygon.Pencil
end
