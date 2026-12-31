import Flows.Billiards3D.Rotation.RotationFields

/-! # Curvature on a rotated disk with Lipschitz Hessian -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {P : Params} {U L : ℝ} {τ : E2 → ℝ} {g : E2 → E2} {a z u v : E2}

/-- Regular arrival time on a convex chart.
The Hessian is bounded and Lipschitz with the same constant. -/
structure Regular (D : Set E2) (τ : E2 → ℝ) (g : E2 → E2) (L : ℝ) : Prop where
  convex : Convex ℝ D
  smooth : ∀ u ∈ D, ContDiffAt ℝ 1 g u ∧ ContDiffAt ℝ 1 τ u
  grad : ∀ u ∈ D, HasFDerivAt τ (innerSL ℝ (g u)) u
  small : ∀ u ∈ D, ‖g u‖ ≤ 1/2
  bound : ∀ u ∈ D, ‖fderiv ℝ g u‖ ≤ L
  lip : ∀ u ∈ D, ∀ v ∈ D, ‖fderiv ℝ g u - fderiv ℝ g v‖ ≤ L*‖u-v‖

variable {D : Set E2}

/-- Variation of the gradient. -/
theorem Regular.gap (h : Regular D τ g L) (hu : u ∈ D) (hv : v ∈ D) :
    ‖g u-g v‖ ≤ L*‖u-v‖ :=
  h.convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h.smooth x hx).1.differentiableAt one_ne_zero) h.bound hv hu

/-- Variation of the data. -/
theorem Regular.data_gap (h : Regular D τ g L) (hu : u ∈ D) (hv : v ∈ D)
    (ha : ‖a‖ ≤ 1/4) (F : Plane) (z : E2) :
    ‖data F τ g z a u-data F τ g z a v‖ ≤ (1+3*L)*‖u-v‖ := by
  have h₁ := h.gap hu hv
  have h₂ := h.lip u hu v hv
  have h₃ : ‖time τ z a u-time τ z a v‖ ≤ 3/4*‖u-v‖ := by
    apply h.convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (time_deriv (h.grad w hw) z a).differentiableAt) _ hv hu
    intro w hw
    rw [(time_deriv (h.grad w hw) z a).fderiv]
    simpa [region] using inside (h.small w hw) ha
  obtain ⟨hp,hp'⟩ := unit F (inside (h.small u hu) ha)
  obtain ⟨hq,hq'⟩ := unit F (inside (h.small v hv) ha)
  have h₄ := direction_inverse F hp hq hp' hq'
  rw [project_lift,project_lift,slope,slope,add_sub_add_right_eq_sub] at h₄
  have hl := (norm_nonneg _).trans (h.bound u hu)
  simp only [data,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,sub_self,norm_zero,
    slope,add_sub_add_right_eq_sub,velocity] at *
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [norm_nonneg (u-v),mul_nonneg hl (norm_nonneg (u-v))]

/-- Uniform Lipschitz curvature.
The constant is independent of the plane, tilt, disk and frame. -/
theorem uniform_lip (P : Params) (hU : 0 ≤ U) (hl : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a : E2) (d r : ℝ)
      (O : E3 ≃ₗᵢ[ℝ] E3), Regular (ball z d) τ g L → ‖a‖ ≤ 1/4 →
      (∀ u ∈ ball z d, |time τ z a u| ≤ U) →
      Surface P (front F τ g z a) (velocity F g a) z d (expansion P U) →
      O e3 = velocity F g a z → r ≤ expansion P U*d/4 →
      Lip K (disk O (front F τ g z a) z d r) := by
  obtain ⟨C,hC,h⟩ := fields U L
  let M := expansion P U
  have hb := P.b_pos
  have hm : 0 < M := by unfold M expansion; positivity
  refine ⟨(M⁻¹ + P.b⁻¹*(M⁻¹+1))*(C*(1+3*L))*M⁻¹,by positivity,?_⟩
  intro F τ g z a d r O hreg ha ht hs ho hr
  apply hs.disk_lip ho hr (by positivity : 0 ≤ C*(1+3*L))
  intro u hu v hv
  have hg (x) (hx : x ∈ ball z d) := inside (hreg.small x hx) ha
  have he (x) (hx : x ∈ ball z d) := data_eq F (hg x hx) (hreg.grad x hx)
    ((hreg.smooth x hx).1.differentiableAt one_ne_zero) z
  have hd (x) (hx : x ∈ ball z d) := data_mem F (hg x hx) (ht x hx) (hreg.bound x hx)
  have H := (h _ (hd u hu) _ (hd v hv)).trans (mul_le_mul_of_nonneg_left
    (hreg.data_gap hu hv ha F z) hC)
  rw [(he u hu).1,(he v hv).1,(he u hu).2,(he v hv).2,← mul_assoc] at H
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at H
  exact H

end Flows.Billiards3D.Front.Rotation
