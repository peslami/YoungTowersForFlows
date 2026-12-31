import Flows.Billiards3D.Rotation.RotationCompare

/-! # Uniform secant estimates on the rotated disk -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {P : Params} {h U : ℝ}

/-- Secant cone for all small tilts.
The size of the permitted tilt depends only on the table parameters,
the advance and the bound on the original arrival time. -/
theorem uniform_cone (hr : room P h) (hU : 0 ≤ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Plane) (g : E2 → E2) (τ : E2 → ℝ) (D : Set E2) (z a : E2),
      Convex ℝ D → (∀ u ∈ D, ‖g u‖ ≤ 1/2) →
      (∀ u ∈ D, HasFDerivAt τ (innerSL ℝ (g u)) u) →
      (∀ u ∈ D, |τ u+h| ≤ U) → (∀ u ∈ D, ‖u-z‖ ≤ 1) →
      LocalCone P.aplus (3/4*P.sf) ((fun u => (source F τ g h u,velocity F g 0 u)) '' D) →
      ‖a‖ ≤ δ →
      LocalCone P.aplus P.b ((fun u => (front F τ g z a u,velocity F g a u)) '' D) := by
  obtain ⟨C,hC,hv⟩ := velocity_secants
  let ε := min (1/4) (h/(16+16*U))
  have hh := hr.1
  have he : 0 < ε := by unfold ε; positivity
  have hs : small U h ε :=
    ⟨he.le,min_le_left _ _,by rw [mul_comm,← le_div_iff₀ (by positivity)]; exact min_le_right _ _⟩
  let M := 2*(P.aplus⁻¹+U)
  have hM : 0 < M := by have := P.aplus_pos; unfold M; positivity
  refine ⟨min ε (min (ε/C) (ε/(3*M))),by positivity,?_⟩
  intro F g τ D z a hD hg ht hτ hz hc ha
  obtain ⟨ha,h₁,h₂⟩ := show ‖a‖ ≤ ε ∧ ‖a‖ ≤ ε/C ∧ ‖a‖ ≤ ε/(3*M) from by
    simpa only [le_min_iff] using ha
  have ha' := ha.trans hs.2.1
  apply preserve_cone hr hc
  intro u hu v hw
  have ht' : |τ v-τ u| ≤ 1/2*‖v-u‖ := by
    rw [← Real.norm_eq_abs]
    apply hD.norm_image_sub_le_of_norm_fderiv_le (fun x hx => (ht x hx).differentiableAt) _ hu hw
    intro x hx
    rw [(ht x hx).fderiv]
    simpa using hg x hx
  apply compare hU hs (hg u hu) (hg v hw) ha' (hz v hw) ha ht' (hτ v hw)
  · have hb := plane_gap hu hw (hg u hu) hc ht' (hτ v hw)
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3*‖a‖)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      change 3*‖a‖*M ≤ ε
      linarith only [(le_div_iff₀ (by positivity : 0 < 3*M)).mp h₂]) (norm_nonneg _)
  · refine (hv F g a u v (hg u hu) (hg v hw) ha').trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [mul_comm];exact (le_div_iff₀ hC).mp h₁)
      (norm_nonneg _)

end Flows.Billiards3D.Front.Rotation
