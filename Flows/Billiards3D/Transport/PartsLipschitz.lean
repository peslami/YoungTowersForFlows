import Flows.Billiards3D.Transport.PartsFlux

/-! # Integration by parts without continuous derivatives of the flux -/

open Billiard3D MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {f : E2 → ℝ}


variable {φ : E2 → ℝ}

/-- Continuity only on the closed support. -/
theorem integrable_product {f g : E2 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) : Integrable (fun x => f x * g x) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ tsupport f
  · exact hf.continuousAt.mul (hg _ h)
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  change 0 = f y * g y
  rw [show f y = 0 from hy,zero_mul]


/-- Integration by parts for a locally Lipschitz flux.
The derivative of the flux is required only almost everywhere.
The test need only be continuously differentiable near its support. -/
theorem compact_parts (hf : LocallyLipschitz f) (hc : HasCompactSupport f)
    (hp : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 φ x) (a : E2) :
    Integrable (fun u => f u * fderiv ℝ φ u a) ∧
    Integrable (fun u => fderiv ℝ f u a * φ u) ∧
    (∫ u, f u * fderiv ℝ φ u a) = -(∫ u, fderiv ℝ f u a * φ u) := by
  have h₁ := integrable_product (g := fun u => fderiv ℝ φ u a) hf.continuous hc
    (fun x hx => ((hp x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  have h := flux_lip hf hp
  obtain ⟨hi,he⟩ := integral_gradient h hc.mul_right (compact_ae h hc.mul_right)
  have hi' : Integrable (fun u => fderiv ℝ (f * φ) u a) := hi.apply_continuousLinearMap a
  have hz : (∫ u, fderiv ℝ (f * φ) u a) = 0 := by
    rw [← ContinuousLinearMap.integral_apply hi a,he]
    rfl
  have H : (fun u => fderiv ℝ f u a * φ u) =ᵐ[volume]
      (fun u => fderiv ℝ (f * φ) u a - f u * fderiv ℝ φ u a) := by
    filter_upwards [compact_ae hf hc] with u hu
    by_cases hx : u ∈ tsupport f
    · have hd := (hu.hasFDerivAt.mul ((hp u hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      rw [hd]
      simp
      ring
    · have hxy : u ∉ tsupport (f * φ) := fun h => hx (tsupport_mul_subset_left h)
      rw [fderiv_of_notMem_tsupport ℝ hx,fderiv_of_notMem_tsupport ℝ hxy,
        image_eq_zero_of_notMem_tsupport hx]
      simp
  refine ⟨h₁,(hi'.sub h₁).congr H.symm,?_⟩
  rw [integral_congr_ae H,integral_sub hi' h₁,hz,zero_sub,neg_neg]

end Flows.Billiards3D.Front.Rotation
