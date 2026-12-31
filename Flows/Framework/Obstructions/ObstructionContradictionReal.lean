module

public import Flows.Framework.Obstructions.ObstructionContradiction
public import Flows.Framework.Mixing.ComplexCorrelation

/-! # A real component pair with the same obstruction -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
variable {P : Type*} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
    (φ : BorelFlow P) {f g : P → ℂ} {c : ℝ}

/-- Real component.
The choice is made once for the entire function. -/
def Component (u : P → ℝ) (f : P → ℂ) : Prop :=
  u = (fun p => (f p).re) ∨ u = (fun p => (f p).im)

omit [MeasurableSpace P] in
/-- Hölder bound on a component. -/
theorem Component.holder [MetricSpace P] {u : P → ℝ} {α K : ℝ}
    (h : Component u f) (hf : HolderControl f α K) : HolderControl u α K := by
  rcases h with rfl|rfl
  · exact hf.components.1
  exact hf.components.2

/-- Measurable component. -/
theorem Component.measurable {u : P → ℝ} (h : Component u f) (hf : Measurable f) : Measurable u := by
  rcases h with rfl|rfl
  · exact Complex.continuous_re.measurable.comp hf
  exact Complex.continuous_im.measurable.comp hf

/-- Bilinear identity on a measurable space.
Explicit measurability suffices even if no metric on the symbolic past has been fixed. -/
theorem component_identity (hF : Measurable f) (hf : ∀ p, ‖f p‖ ≤ 1)
    (hG : Measurable g) (hg : ∀ p, ‖g p‖ ≤ 1) (t : ℝ) :
    (correlation φ μ f g t).re =
      correlation φ μ (fun p => (f p).re) (fun p => (g p).re) t -
      correlation φ μ (fun p => (f p).im) (fun p => (g p).im) t ∧
    (correlation φ μ f g t).im =
      correlation φ μ (fun p => (f p).re) (fun p => (g p).im) t +
      correlation φ μ (fun p => (f p).im) (fun p => (g p).re) t := by
  have hi : Integrable f μ := Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall hf)
  have hj : Integrable g μ := Integrable.of_bound hG.aestronglyMeasurable 1 (.of_forall hg)
  have hp : Integrable (fun p => f p * g (φ.act t p)) μ :=
    Integrable.of_bound (hF.mul (hG.comp (φ.time t))).aestronglyMeasurable 1
      (.of_forall fun p => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _))
  have hu (u v : ℂ → ℝ) (a : Continuous u) (b : Continuous v)
      (ha : ∀ z, |u z| ≤ ‖z‖) (hb : ∀ z, |v z| ≤ ‖z‖) :
      Integrable (fun p => u (f p) * v (g (φ.act t p))) μ := by
    apply Integrable.of_bound ((a.measurable.comp hF).mul
      (b.measurable.comp (hG.comp (φ.time t)))).aestronglyMeasurable 1
    refine .of_forall fun p => ?_
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((ha _).trans (hf _))).trans ((hb _).trans (hg _))
  have hr := hu _ _ Complex.continuous_re Complex.continuous_re Complex.abs_re_le_norm Complex.abs_re_le_norm
  have hs := hu _ _ Complex.continuous_im Complex.continuous_im Complex.abs_im_le_norm Complex.abs_im_le_norm
  have ht := hu _ _ Complex.continuous_re Complex.continuous_im Complex.abs_re_le_norm Complex.abs_im_le_norm
  have hv := hu _ _ Complex.continuous_im Complex.continuous_re Complex.abs_im_le_norm Complex.abs_re_le_norm
  have re {u : P → ℂ} (h : Integrable u μ) :
      (∫ p, u p ∂μ).re = ∫ p, (u p).re ∂μ := (integral_re h).symm
  have im {u : P → ℂ} (h : Integrable u μ) :
      (∫ p, u p ∂μ).im = ∫ p, (u p).im ∂μ := (integral_im h).symm
  simp only [correlation,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    re hi,re hj,re hp,im hi,im hj,im hp]
  rw [integral_sub hr hs,integral_add ht hv]
  constructor <;> ring

/-- A real obstruction.
If every real pair had the prescribed decay, the sum of its four constants
would bound the complex correlation at the same rate. -/
theorem real_pair (hF : Measurable f) (hf : ∀ p, ‖f p‖ ≤ 1)
    (hG : Measurable g) (hg : ∀ p, ‖g p‖ ≤ 1)
    (hn : ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖correlation φ μ f g t‖ ≤ C * Real.exp (-c*t)) :
    ∃ u v : P → ℝ, Component u f ∧ Component v g ∧
      ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |correlation φ μ u v t| ≤ C * Real.exp (-c*t) := by
  by_contra h
  have he (u v : P → ℝ) (hu : Component u f) (hv : Component v g) :
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |correlation φ μ u v t| ≤ C * Real.exp (-c*t) :=
    by_contra fun hc => h ⟨u,v,hu,hv,hc⟩
  obtain ⟨A,ha⟩ := he _ _ (.inl rfl) (.inl rfl)
  obtain ⟨B,hb⟩ := he _ _ (.inr rfl) (.inr rfl)
  obtain ⟨D,hd⟩ := he _ _ (.inl rfl) (.inr rfl)
  obtain ⟨E,he'⟩ := he _ _ (.inr rfl) (.inl rfl)
  apply hn
  refine ⟨(A+B)+(D+E),fun t ht => ?_⟩
  obtain ⟨hr,hi⟩ := component_identity (μ := μ) φ hF hf hG hg t
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hr,hi,add_mul,add_mul,add_mul]
  exact add_le_add ((abs_sub _ _).trans (add_le_add (ha t ht) (hb t ht)))
    ((abs_add_le _ _).trans (add_le_add (hd t ht) (he' t ht)))

end
end Flows.Framework.YoungStructure.Obstruction
