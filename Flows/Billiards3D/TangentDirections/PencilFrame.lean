import Flows.Billiards3D.TangentDirections.PencilGradient

/-! # Motion on the incidence manifold of tangent lines -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

open Curvature

def frame (x : X) := perpOp (direct x.1) x.2

def tangent (c : E3) (r : ℝ) (x : X) := (c+r • direct (frame x),direct x.1)

def liftDir (x : X) (y : E3) := (‖x.1‖ • y,⟪direct x.1,x.2⟫ • y)

theorem dir_apply (hp : p ≠ 0) (hy : ⟪y,direct p⟫ = 0) :
    fderiv ℝ direct p (‖p‖ • y) = y := by
  rw [map_smul,direct_deriv hp]
  exact perp_fixed hy

theorem frame_deriv (hx : x.1 ≠ 0) (hy : ⟪y,direct x.1⟫ = 0) :
    DifferentiableAt ℝ frame x ∧
    fderiv ℝ frame x (liftDir x y) = ‖frame x‖ • ((-⟪direct (frame x),y⟫) • direct x.1) := by
  have ha := (direct_diff hx).hasFDerivAt.comp x (hasFDerivAt_fst (p := x))
  have hb := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hs := hb.sub ((ha.inner ℝ hb).smul ha)
  change HasFDerivAt frame _ x at hs
  refine ⟨hs.differentiableAt,?_⟩
  have hf : ‖frame x‖ * ⟪direct (frame x),y⟫ = ⟪y,x.2⟫ := by
    rw [← real_inner_smul_left,norm_direct,frame,perpOp_apply,inner_sub_left,real_inner_smul_left,
      real_inner_comm y (direct x.1),hy,mul_zero,sub_zero,real_inner_comm y x.2]
  rw [hs.fderiv]
  simp only [sub_apply,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,fderivInnerCLM_apply,ContinuousLinearMap.prod_apply]
  change ⟪direct x.1,x.2⟫ • y - (⟪direct x.1,x.2⟫ • (fderiv ℝ direct x.1 (‖x.1‖ • y)) +
    (⟪direct x.1,⟪direct x.1,x.2⟫ • y⟫ + ⟪fderiv ℝ direct x.1 (‖x.1‖ • y),x.2⟫) • direct x.1) = _
  rw [dir_apply hx hy,real_inner_smul_right,real_inner_comm y (direct x.1),hy,mul_zero,zero_add,
    smul_smul, mul_neg, hf]
  module

theorem tangent_deriv (hx : x.1 ≠ 0) (hv : frame x ≠ 0) (c : E3) (r : ℝ)
    (hy : ⟪y,direct x.1⟫ = 0) :
    DifferentiableAt ℝ (tangent c r) x ∧
    fderiv ℝ (tangent c r) x (liftDir x y) =
      variation (direct x.1) (r • direct (frame x)) y := by
  have ha := (direct_diff hx).hasFDerivAt.comp x (hasFDerivAt_fst (p := x))
  obtain ⟨hf,hd⟩ := frame_deriv hx hy
  have hb := (direct_diff hv).hasFDerivAt.comp x hf.hasFDerivAt
  have ht := ((hb.const_smul r).const_add c).prodMk ha
  change HasFDerivAt (tangent c r) _ x at ht
  have ho : ⟪(-⟪direct (frame x),y⟫) • direct x.1,direct (frame x)⟫ = 0 := by
    rw [real_inner_smul_left,real_inner_comm (direct (frame x)) (direct x.1)]
    unfold direct
    rw [real_inner_smul_left,real_inner_smul_left]
    have h : ⟪frame x,direct x.1⟫ = 0 := orth (direct_norm hx) _
    rw [show ⟪frame x,‖x.1‖⁻¹ • x.1⟫ = 0 from h]
    ring
  refine ⟨ht.differentiableAt,?_⟩
  rw [ht.fderiv,ContinuousLinearMap.prod_apply,smul_apply,ContinuousLinearMap.comp_apply,
    hd,dir_apply hv ho]
  change (_,fderiv ℝ direct x.1 (‖x.1‖ • y)) = ((-⟪r • direct (frame x),y⟫) • direct x.1,y)
  rw [dir_apply hx hy,real_inner_smul_left,smul_smul,mul_neg]

theorem tangent_rank {w : Walls} {a c : E3} {ρ : ℝ} (hx : x.1 ≠ 0) (hv : frame x ≠ 0)
    (h : Regular l w (tangent a ρ x)) (hl : 0 < l)
    (ht : l ≤ -tanS c (route w (tangent a ρ x))) (hr : 0 < r)
    (hg : tanH c r (route w (tangent a ρ x)) = 0) :
    fderiv ℝ ((tanH c r ∘ route w) ∘ tangent a ρ) x ≠ 0 := by
  obtain ⟨y,hy,_,hd⟩ := h.gradient hl (direct_norm hx) ht hr hg (ρ • direct (frame x))
  obtain ⟨hh,he⟩ := tangent_deriv hx hv a ρ hy
  have h' := (signed_deriv (h.speed (direct_norm hx)) c r 0).1.comp _ h.diff
  intro hz
  rw [fderiv_comp _ h' hh] at hz
  have hz' := DFunLike.congr_fun hz (liftDir x y)
  rw [ContinuousLinearMap.comp_apply,he] at hz'
  exact (mul_pos (mul_pos two_pos hl) hr).not_ge (hd.trans_eq hz')

end Flows.Billiards3D.Section.Polygon.Pencil
end
