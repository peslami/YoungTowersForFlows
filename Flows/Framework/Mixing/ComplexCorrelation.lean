module

public import Flows.Framework.Mixing.HolderMixing

/-! # Real and imaginary parts of correlations -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework
variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E]
    {α β δ K L P d t : ℝ}
variable [MeasurableSpace M] {ψ : BorelFlow M} {μ : Measure M}
    {𝕜 : Type*} [RCLike 𝕜]
variable {f g : M → ℂ}

omit [MeasurableSpace M] in
/-- Real components. The real and imaginary
parts inherit both upper bounds with the same exponent. -/
theorem HolderControl.components (h : HolderControl f α K) :
    HolderControl (fun x => (f x).re) α K ∧ HolderControl (fun x => (f x).im) α K := by
  refine ⟨⟨h.nonneg,fun x => ?_,fun x y => ?_⟩,⟨h.nonneg,fun x => ?_,fun x y => ?_⟩⟩
  · rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (h.bound _)
  · rw [Real.norm_eq_abs,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h.variation _ _)
  · rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (h.bound _)
  · rw [Real.norm_eq_abs,← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (h.variation _ _)

variable [BorelSpace M]

/-- Component identities. The second observable
is multiplied directly, so the imaginary product enters the real
part with a minus sign. -/
theorem correlation_parts [IsFiniteMeasure μ] (ψ : BorelFlow M)
    (hf : HolderControl f α K) (hg : HolderControl g β L) (ha : 0 < α)
    (hb : 0 < β) (t : ℝ) :
    (correlation ψ μ f g t).re =
      correlation ψ μ (fun x => (f x).re) (fun x => (g x).re) t -
      correlation ψ μ (fun x => (f x).im) (fun x => (g x).im) t ∧
    (correlation ψ μ f g t).im =
      correlation ψ μ (fun x => (f x).re) (fun x => (g x).im) t +
      correlation ψ μ (fun x => (f x).im) (fun x => (g x).re) t := by
  have re {u : M → ℂ} (hu : Integrable u μ) :
      (∫ x, u x ∂μ).re = ∫ x, (u x).re ∂μ := (integral_re hu).symm
  have im {u : M → ℂ} (hu : Integrable u μ) :
      (∫ x, u x ∂μ).im = ∫ x, (u x).im ∂μ := (integral_im hu).symm
  have hi := hf.integrable (μ := μ) ha
  have hj := hg.integrable (μ := μ) hb
  have hp := hf.product (μ := μ) hg ha hb ψ t
  obtain ⟨h₁,h₂⟩ := hf.components
  obtain ⟨h₃,h₄⟩ := hg.components
  simp only [correlation,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    re hi,re hj,re hp,im hi,im hj,im hp]
  rw [integral_sub (h₁.product h₃ ha hb ψ t) (h₂.product h₄ ha hb ψ t),
    integral_add (h₁.product h₄ ha hb ψ t) (h₂.product h₃ ha hb ψ t)]
  constructor <;> ring

/-- Complex Hölder mixing. The four real
correlations give the same exponential rate. -/
theorem CorrelationRate.complex [IsFiniteMeasure μ] (h : CorrelationRate ψ μ ℝ α β P d)
    (ha : 0 < α) (hb : 0 < β) : CorrelationRate ψ μ ℂ α β (4*P) d := by
  intro f g K L hf hg t ht
  obtain ⟨hr,hi⟩ := correlation_parts (μ := μ) ψ hf hg ha hb t
  obtain ⟨h₁,h₂⟩ := hf.components
  obtain ⟨h₃,h₄⟩ := hg.components
  have hu (a b : M → ℝ) (hₐ : HolderControl a α K) (hᵦ : HolderControl b β L) :
      |correlation ψ μ a b t| ≤ P * Real.exp (-d*t) * K * L := by
    rw [← Real.norm_eq_abs]
    exact h _ _ _ _ hₐ hᵦ t ht
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hr,hi]
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (hu _ _ h₁ h₃) (hu _ _ h₂ h₄)))
    ((abs_add_le _ _).trans (add_le_add (hu _ _ h₁ h₄) (hu _ _ h₂ h₃)))).trans_eq ?_
  ring

/-- Exponential mixing given the Lipschitz
correlation estimate. The constants of the second approximation
depend only on the exponents and the input constants. -/
theorem holder_mixing_of_lipschitz (hm : μ univ = 1)
    (h : ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate ψ μ ℝ α 1 P d)
    (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate ψ μ ℂ α β P d := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  obtain ⟨P,d,hp,hd,he⟩ := h α ha ha'
  exact ⟨4*(2+P),β*d,by positivity,mul_pos hb hd,(he.holder hm hd ha hb hb').complex ha hb⟩

end Flows.Framework
