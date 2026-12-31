import Flows.Billiards3D.Transport.PartsLower

/-! # Preservation of the positive cone at the first plane impact -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
namespace Transverse
variable {F : Plane} {g : E2 → E2} {a u s : E2}


open Angular
variable {P : Params} {ℓ : StdPair} {h : ℝ}


/-- Symmetry and lower bound of the plane Hessian. -/
theorem hessian_cone (hF : Centered P ℓ F h) (hu : u ∈ domain F ℓ) :
    let H := fderiv ℝ (grad F ℓ) u
    (∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫) ∧ ∀ v, lower P h*‖v‖^2 ≤ ⟪v,H v⟫ := by
  intro H
  let x := inv F ℓ u
  let B : Mat := (ℓ.B x : Mat)
  let t := arrival F ℓ x
  have hx : x ∈ ℓ.D := (inv_mem hu).1
  have hs : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫ := StdGraph.B_symm (hF.graph.contDiffAt_of_mem hx)
  have hz : B (ℓ.vel x) = 0 := ℓ.toStdGraph.B_vel _
  have hn : ∀ v, 0 ≤ ⟪v,B v⟫ := hF.graph.B_nonneg' P.a_pos.le hx
  have ht : t ∈ Icc 0 (2*h) := (hF.jet_mem hu).1.1
  have he : transport (jet F ℓ u) = liftMat (Uop t B) := (lift_free _ _).symm
  have eq (v w : E2) : ⟪H v,w⟫ = ⟪Uop t B (F.E v),F.E w⟫ := by
    unfold H
    rw [hF.hessian hu,he,ContinuousLinearMap.comp_apply,dir,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  constructor
  · intro v w
    rw [eq,real_inner_comm (H w) v,eq,Uop_symm (isUnit_one_add_smul ht.1 hn) hs,real_inner_comm]
  · intro v
    rw [real_inner_comm,eq,real_inner_comm]
    exact transport_lower F ht (ℓ.norm_vel x) (hF.angle hx).2 hs hz hn
      (hF.graph.norm_B_apply_le P.a_pos.le hx) (fun _ hv => hF.graph.a_le_B_perp hx hv) v

/-- Oblique projection dominates transverse length. -/
theorem along_lower (F : Plane) (hs : s ∈ region) {v : E3} (hv : ⟪v,lift F s⟫ = 0) :
    ‖v‖^2 ≤ ‖along F s v‖^2 := by
  have h := congrArg (inner ℝ v) (split F hs v)
  rw [inner_add_right,real_inner_smul_right,hv,mul_zero,add_zero,real_inner_self_eq_norm_sq] at h
  have he := real_inner_le_norm v (F.E (along F s v))
  rw [F.E.norm_map,← h] at he
  nlinarith [sq_nonneg (‖v‖-‖along F s v‖)]

/-- Curvature of each small tilt at its first flight. -/
theorem tilted_cone (hF : Centered P ℓ F h) (hu : u ∈ domain F ℓ) (ha : ‖a‖ ≤ 1/4) :
    let K := curvature F (grad F ℓ) a u
    let p := velocity F (grad F ℓ) a u
    K p = 0 ∧ (∀ v, K (F.E v) = fderiv ℝ (velocity F (grad F ℓ) a) u v) ∧
    (∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) ∧ (∀ v, 0 ≤ ⟪v,K v⟫) ∧
    ∀ v, ⟪v,p⟫ = 0 → lower P h*‖v‖^2 ≤ ⟪v,K v⟫ := by
  intro K p
  have hs : ∀ᶠ x in 𝓝 u, slope (grad F ℓ) a x ∈ region :=
    (hF.inverse.2.1.eventually_mem hu).mono fun x hx => inside (hF.angle (inv_mem hx).1).2 ha
  have h₀ := hs.self_of_nhds
  have he (v w : E3) : ⟪K v,w⟫ =
      ⟪fderiv ℝ (grad F ℓ) u (along F (slope (grad F ℓ) a u) v),
        along F (slope (grad F ℓ) a u) w⟫ :=
    dual F ((hF.smooth_plane hu).2.2.differentiableAt one_ne_zero) hs _ _
  obtain ⟨hsym,hb⟩ := hessian_cone hF hu
  have hl : 0 ≤ lower P h := div_nonneg P.a_pos.le (sq_nonneg _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [K,p,velocity,curvature,ContinuousLinearMap.comp_apply,along_ray _ h₀,map_zero]
  · intro v
    rw [show K = curvature _ _ _ _ from rfl,curvature,ContinuousLinearMap.comp_apply,plane]
  · intro v w
    rw [he,real_inner_comm (K w) v,he,hsym,real_inner_comm]
  · intro v
    rw [real_inner_comm,he,real_inner_comm]
    exact (mul_nonneg hl (sq_nonneg _)).trans (hb _)
  · intro v hv
    rw [real_inner_comm,he,real_inner_comm]
    exact (mul_le_mul_of_nonneg_left (along_lower F h₀ hv) hl).trans (hb _)

end Transverse
end Flows.Billiards3D.Front.Rotation
