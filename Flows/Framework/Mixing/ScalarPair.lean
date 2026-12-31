module

public import Flows.Framework.Mixing.ComplexCorrelation

/-! # Bilinear estimates from four real component estimates -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

/-- Real coordinates of an integral.
The two component integrals use the same measure. -/
theorem integral_parts (h : Integrable f μ) :
    (∫ x, f x ∂μ).re = (∫ x, (f x).re ∂μ) ∧
    (∫ x, f x ∂μ).im = (∫ x, (f x).im ∂μ) :=
  ⟨(integral_re h).symm,(integral_im h).symm⟩

/-- Bilinear integral.
A bound on the product of the moduli gives integrability of all four real products. -/
theorem bilinear_parts (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => ‖f x‖ * ‖g x‖) μ) :
    (∫ x, f x * g x ∂μ).re =
      (∫ x, (f x).re * (g x).re ∂μ) - (∫ x, (f x).im * (g x).im ∂μ) ∧
    (∫ x, f x * g x ∂μ).im =
      (∫ x, (f x).re * (g x).im ∂μ) + (∫ x, (f x).im * (g x).re ∂μ) := by
  have hp : Integrable (fun x => f x * g x) μ :=
    hi.mono' (hf.mul hg).aestronglyMeasurable (.of_forall fun x => (norm_mul _ _).le)
  have hu (u v : ℂ → ℝ) (a : Continuous u) (b : Continuous v)
      (ha : ∀ z, |u z| ≤ ‖z‖) (hb : ∀ z, |v z| ≤ ‖z‖) :
      Integrable (fun x => u (f x) * v (g x)) μ := by
    refine hi.mono' ((a.measurable.comp hf).mul (b.measurable.comp hg)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) (norm_nonneg _)
  have hr := hu _ _ Complex.continuous_re Complex.continuous_re Complex.abs_re_le_norm Complex.abs_re_le_norm
  have hs := hu _ _ Complex.continuous_im Complex.continuous_im Complex.abs_im_le_norm Complex.abs_im_le_norm
  have ht := hu _ _ Complex.continuous_re Complex.continuous_im Complex.abs_re_le_norm Complex.abs_im_le_norm
  have hv := hu _ _ Complex.continuous_im Complex.continuous_re Complex.abs_im_le_norm Complex.abs_re_le_norm
  rw [(integral_parts hp).1,(integral_parts hp).2]
  simp only [Complex.mul_re,Complex.mul_im,integral_sub hr hs,integral_add ht hv,and_self]

/-- Four bounds for a bilinear error.
Both means enter without conjugation. -/
theorem bilinear_bound {w a b : ℂ} {r s t u K : ℝ} (hr : w.re = r-s) (hi : w.im = t+u)
    (h₁ : |r-a.re*b.re| ≤ K) (h₂ : |s-a.im*b.im| ≤ K)
    (h₃ : |t-a.re*b.im| ≤ K) (h₄ : |u-a.im*b.re| ≤ K) :
    ‖w-a*b‖ ≤ 4*K := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,hr,hi,
    sub_sub_sub_comm,add_sub_add_comm]
  exact (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂))
    ((abs_add_le _ _).trans (add_le_add h₃ h₄))).trans_eq (by ring)

end
end Flows.Framework
