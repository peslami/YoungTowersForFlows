import Flows.Billiards3D.Rotation.RotationHessian

/-! # Uniform Lipschitz Hessian on projected leaves -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

open Angular

variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

namespace Centered
variable (a : Centered P ℓ F h)
include a

/-- Gradient of the arrival time. -/
theorem gradient (hu : u ∈ domain F ℓ) :
    HasFDerivAt (delay F ℓ h) (innerSL ℝ (grad F ℓ u)) u :=
  ((a.smooth_plane hu).2.1.differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun w => (a.deriv hu w).1)

/-- Hessian as compression of transported curvature. -/
theorem hessian (hu : u ∈ domain F ℓ) :
    fderiv ℝ (grad F ℓ) u = (dir F).comp
      ((transport (jet F ℓ u)).comp F.E.toContinuousLinearMap) := by
  have he := (dir F).hasFDerivAt.comp u
    ((a.smooth_plane hu).1.differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ (dir F ∘ ray F ℓ) u = _
  rw [he.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  rw [ContinuousLinearMap.comp_apply,(a.deriv hu w).2]
  rfl

/-- Uniform Hessian bound. -/
theorem hessian_bound (hu : u ∈ domain F ℓ) :
    ‖fderiv ℝ (grad F ℓ) u‖ ≤ P.Z := by
  rw [a.hessian hu]
  obtain ⟨⟨ht,hk⟩,hp⟩ := a.jet_mem hu
  let x := jet F ℓ u
  have hi : ‖Ring.inverse (1+x.1 • x.2)‖ ≤ 1 :=
    (lift_res_bound (Y := (x.2 : Mat)) ht.1 hp).2
  have hm : ‖transport x‖ ≤ P.Z := by
    rw [mem_closedBall,dist_zero_right] at hk
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hi).trans hk)
  have he : ‖dir F‖ ≤ 1 := by
    rw [dir,ContinuousLinearMap.adjoint.norm_map]
    exact F.E.norm_toContinuousLinearMap_le
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) he).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) F.E.norm_toContinuousLinearMap_le).trans hm)))

/-- Variation in the duration and original curvature. -/
theorem jet_gap {D : Set E2} (hs : Convex ℝ D) (hd : D ⊆ domain F ℓ)
    (hl : Lip K ℓ) (hk : 0 ≤ K) (hu : u ∈ D) (hv : v ∈ D) :
    ‖jet F ℓ u-jet F ℓ v‖ ≤ (1+K)*‖u-v‖ := by
  have ht : ‖delay F ℓ h u-delay F ℓ h v‖ ≤ 1/2*‖u-v‖ := by
    apply hs.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (a.gradient (hd hx)).differentiableAt) _ hv hu
    intro x hx
    rw [(a.gradient (hd hx)).fderiv]
    simpa [grad,ray] using (a.angle (inv_mem (hd hx)).1).2
  obtain ⟨hu',eu⟩ := inv_mem (hd hu)
  obtain ⟨hv',ev⟩ := inv_mem (hd hv)
  have hp := a.expand hv' hu'
  rw [eu,ev] at hp
  have hb := (hl _ hu' _ hv').trans (mul_le_mul_of_nonneg_left hp hk)
  simp only [delay,sub_sub_sub_cancel_right] at ht
  simp only [jet,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff]
  constructor <;> linarith [norm_nonneg (u-v),mul_nonneg hk (norm_nonneg (u-v))]

end Centered

/-- A common regularity constant for all convex subdomains. -/
theorem regular (P : Params) (h : ℝ) (hk : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ℓ : StdPair) (F : Plane), Centered P ℓ F h → Lip K ℓ →
    ∀ D ⊆ domain F ℓ, Convex ℝ D → Regular D (delay F ℓ h) (grad F ℓ) L := by
  obtain ⟨C,hC,hb⟩ := transport_bound P h
  refine ⟨max P.Z (C*(1+K)),P.Z_pos.le.trans (le_max_left _ _),?_⟩
  intro ℓ F a hl D hd hs
  refine ⟨hs,fun _ hx => ⟨(a.smooth_plane (hd hx)).2.2,(a.smooth_plane (hd hx)).2.1⟩,
    fun _ hx => a.gradient (hd hx),fun _ hx => (a.angle (inv_mem (hd hx)).1).2,
    fun _ hx => (a.hessian_bound (hd hx)).trans (le_max_left _ _),?_⟩
  intro u hu v hv
  have he := (hb _ (a.jet_mem (hd hu)) _ (a.jet_mem (hd hv))).trans
    (mul_le_mul_of_nonneg_left (a.jet_gap hs hd hl hk hu hv) hC)
  rw [← mul_assoc] at he
  rw [a.hessian (hd hu),a.hessian (hd hv)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  refine (project_le F _ _).trans ?_
  rw [← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometry.coe_toContinuousLinearMap,F.E.norm_map]
  exact mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (norm_nonneg _))) (norm_nonneg _)

end Flows.Billiards3D.Front.Rotation
