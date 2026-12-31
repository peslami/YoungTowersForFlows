import Flows.Billiards3D.Transport.WeakChange
import Flows.Billiards3D.Transport.PartsDensity

/-! # Bounding the correction in the original coordinates -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {U : Set E2} {ψ : E2 → E2} {x : E2} {f : E2 → ℝ}
variable {ρ j p c η : E2 → ℝ} {Y Z : E2 → E2} {C J E R : ℝ}

/-- Cancellation of the chart density.
The absolute determinant occurs once on each side. -/
theorem correction_in_chart
    (hd : divergence Z (ψ x) * ρ x =
      divergence (fun u => ρ u • ((j u * (p u * c u)) • Y u)) x)
    (hρ : DifferentiableAt ℝ ρ x) (hn : ρ x ≠ 0)
    (hj : DifferentiableAt ℝ j x) (hc : DifferentiableAt ℝ (p*c) x)
    (hY : DifferentiableAt ℝ Y x) (η : E2 → ℝ) :
    j x * (p x * η x) - divergence Z (ψ x) =
      Chart.coefficient ρ j p c η (fun i u => ⟪Y u,EuclideanSpace.single i (1:ℝ)⟫)
        (fun i => EuclideanSpace.single i 1) x := by
  let v (i : Fin 2) : E2 := EuclideanSpace.single i 1
  let F (i : Fin 2) (u : E2) := ⟪Y u,v i⟫
  have hf (i) : DifferentiableAt ℝ (F i) x := hY.inner ℝ (differentiableAt_const _)
  have he (i) : flux (Chart.multiplier ρ j p) c F i =
      fun u => ⟪ρ u • ((j u * (p u * c u)) • Y u),v i⟫ := by
    ext u
    simp only [flux,Chart.multiplier,F,Pi.mul_apply,real_inner_smul_left]
    ring
  apply mul_left_cancel₀ hn
  rw [← Chart.correction_eq hρ hn hj hc hf v η,mul_sub,mul_comm (ρ x) (divergence _ _),hd]
  simp only [correction,he,divergence,v]
  simp only [Chart.multiplier,Pi.mul_apply]
  ring

/-- Uniform bound after returning to the original labels. -/
theorem correction_bound
    (hd : divergence Z (ψ x) * ρ x =
      divergence (fun u => ρ u • ((j u * (p u * c u)) • Y u)) x)
    (hρ : DifferentiableAt ℝ ρ x) (hn : ρ x ≠ 0)
    (hj : DifferentiableAt ℝ j x) (hc : DifferentiableAt ℝ (p*c) x)
    (hY : DifferentiableAt ℝ Y x)
    (hp : |p x * c x| ≤ 1) (hs : |j x| ≤ J)
    (hD : ∀ v, |fderiv ℝ ρ x v / ρ x| ≤ C*R*‖v‖)
    (hJ : ‖fderiv ℝ j x‖ ≤ J*R) (hC : ‖fderiv ℝ (p*c) x‖ ≤ C*R)
    (he : ‖Y x‖ ≤ E) (ht : ‖fderiv ℝ Y x‖ ≤ C*E*R)
    (hη : |p x * η x| ≤ C*E*R) :
    |j x * (p x * η x) - divergence Z (ψ x)| ≤ (7*C+2)*J*E*R := by
  rw [correction_in_chart hd hρ hn hj hc hY η]
  refine Chart.coefficient_bound ⟨hp,hs,?_,?_,?_,?_,?_⟩ hη
  · intro i; simpa using hD (EuclideanSpace.single i 1)
  · intro i; simpa [Real.norm_eq_abs] using
      (fderiv ℝ j x).le_of_opNorm_le hJ (EuclideanSpace.single i 1)
  · intro i; simpa [Real.norm_eq_abs] using
      (fderiv ℝ (p*c) x).le_of_opNorm_le hC (EuclideanSpace.single i 1)
  · intro i
    exact (abs_real_inner_le_norm _ _).trans (by simpa using he)
  intro i
  let v : E2 := EuclideanSpace.single i 1
  have hm : (fun u => ⟪Y u,v⟫) = (innerSL ℝ v) ∘ Y := by
    ext u; exact real_inner_comm _ _
  rw [hm,fderiv_comp _ (innerSL ℝ v).differentiableAt hY,
    ContinuousLinearMap.comp_apply,(innerSL ℝ v).hasFDerivAt.fderiv,innerSL_apply_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  simpa [v] using (fderiv ℝ Y x).le_of_opNorm_le ht v

end Flows.Billiards3D.Front.Rotation
