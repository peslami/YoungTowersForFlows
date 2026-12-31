import Flows.Billiards3D.Transport.TransportSpatial

/-! # The frame on the initial plane -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}
open ContinuousLinearMap
local notation "Frame" => E2 →L[ℝ] E3
variable {f : E2 → J} {ψ : E2 → E2} {u : E2} {A : Frame}

open Transverse
variable {F : Plane} {g : E2 → E2} {τ : E2 → ℝ} {z b : E2}

/-- Orthogonal projection of an initial position variation. -/
theorem initial_frame (hf : f =ᶠ[𝓝 u]
    (fun v => ((F.Q v,velocity F g b v),time τ z b v)))
    (hg : DifferentiableAt ℝ g u) (ht : HasFDerivAt τ (innerSL ℝ (g u)) u)
    (hs : slope g b u ∈ region) :
    (∀ v : E2, spatial f u v = F.E v - ⟪v,slope g b u⟫ • velocity F g b u) ∧
    spin f u = fderiv ℝ (velocity F g b) u := by
  have hd : DifferentiableAt ℝ (velocity F g b) u :=
    ((lift_deriv F hs).comp u (same_hessian hg b)).differentiableAt
  have hq : HasFDerivAt F.Q F.E.toContinuousLinearMap u :=
    F.E.toContinuousLinearMap.hasFDerivAt.const_add F.q
  have h := ((hq.prodMk hd.hasFDerivAt).prodMk (time_deriv ht z b)).congr_of_eventuallyEq hf
  constructor
  · intro v
    rw [spatial_apply,h.fderiv,hf.eq_of_nhds,real_inner_comm]
    simp
  rw [spin,h.fderiv]
  rfl

/-- Intrinsic recovery equals the oblique projection. -/
theorem plane_recovery (F : Plane) {s : E2} (hs : s ∈ region)
    (he : ∀ v, A v = F.E v - ⟪v,s⟫ • lift F s) :
    Function.Injective A ∧ (∀ v, ⟪A v,lift F s⟫ = 0) ∧ recover A = along F s := by
  have hi (v) : along F s (A v) = v := by
    rw [he,map_sub,map_smul,along_ray F hs,smul_zero,sub_zero,Transverse.plane]
  have hp (v) : ⟪A v,lift F s⟫ = 0 := by
    have h : ⟪F.E v,lift F s⟫ = ⟪v,s⟫ := by
      calc
        _ = ⟪v,dir F (lift F s)⟫ := (adjoint_inner_right _ _ _).symm
        _ = _ := by rw [project_lift]
    rw [he,inner_sub_left,real_inner_smul_left,h,real_inner_self_eq_norm_sq,(unit F hs).1]
    ring
  refine ⟨Function.LeftInverse.injective hi,hp,
    recover_unique hp hi (along_ray F hs) ?_ (unit F hs).1⟩
  intro w hw
  have hx := Transverse.split F hs w
  have hy := hp (along F s w)
  rw [he,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(unit F hs).1] at hy
  have hz := congrArg (fun y => ⟪y,lift F s⟫) hx
  simp only [hw,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(unit F hs).1] at hz
  rw [he,show ⟪along F s w,s⟫ = -(⟪F.N,w⟫*(altitude s)⁻¹) by linarith,neg_smul,sub_neg_eq_add]
  exact hx.symm

end Flows.Billiards3D.Front.Rotation.Transport
