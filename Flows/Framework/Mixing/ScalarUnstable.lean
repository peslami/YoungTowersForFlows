module

public import Flows.Framework.Mixing.ScalarPair
public import Flows.Framework.Mixing.ShadowRate

/-! # Complex densities on unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {V : T.Realization} {f : M → ℂ} {K α : ℝ}

/-- Complex density regular along unstable plaques.
The height and future estimates use the squared complex modulus. -/
structure ComplexUnstableRegular (V : T.Realization) (f : M → ℂ) (K α : ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ p, ‖f p‖ ≤ K
  estimates : ∀ᵐ y ∂V.E.m.snd, ∀ (x z : X) (I : Set ℝ), OrdConnected I →
    I ⊆ Ioo (-V.previousTime y) 0 → (∃ a, I ⊆ Icc a (a+1)) →
    (∫ v in I, ‖f (ψ.act v (T.u (x,V.π y))) - f (ψ.act v (T.u (z,V.π y)))‖^2) ≤
      K^2 * dist x z ^ (2*α) ∧
    ∀ b : ℝ, |b| ≤ 1 →
      (∫ v in I ∩ {v | v+b ∈ I},
        ‖f (ψ.act (v+b) (T.u (x,V.π y))) - f (ψ.act v (T.u (x,V.π y)))‖^2) ≤
          K^2 * |b| ^ (2*α)

omit [MetricSpace M] in
/-- Projection on a real coordinate.
The bounded interval and the uniform estimate give integrability of the majorant. -/
theorem component_window (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ K)
    {u : ℂ → ℝ} (hu : ∀ x y, |u x-u y| ≤ ‖x-y‖) {I : Set ℝ} {a : ℝ}
    (hi : I ⊆ Icc a (a+1)) {p q : ℝ → M} (hp : Measurable p) (hq : Measurable q) :
    (∫ v in I, |u (f (p v))-u (f (q v))|^2) ≤ (∫ v in I, ‖f (p v)-f (q v)‖^2) := by
  have hm : IntegrableOn (fun v => ‖f (p v)-f (q v)‖^2) I := by
    refine ((integrableOn_const (C := (K+K)^2)
      (by simp [Real.volume_Icc])).mono_set hi).mono'
      (((hf.comp hp).sub (hf.comp hq)).norm.pow_const (2 : ℕ)).aestronglyMeasurable
      (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) _
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hm
    (.of_forall fun _ => pow_le_pow_left₀ (abs_nonneg _) (hu _ _) _)

/-- Component regularity.
Keep the same set of pasts, intervals and shifts. -/
theorem ComplexUnstableRegular.component (h : V.ComplexUnstableRegular f K α)
    {u : ℂ → ℝ} (hm : Continuous u) (hb : ∀ x, |u x| ≤ ‖x‖)
    (hu : ∀ x y, |u x-u y| ≤ ‖x-y‖) :
    V.UnstableRegular (fun p => u (f p)) K α := by
  refine ⟨hm.measurable.comp h.measurable,fun p => (hb _).trans (h.bound _),?_⟩
  filter_upwards [h.estimates] with y hy x z I hi hn hl
  obtain ⟨h₁,h₂⟩ := hy x z I hi hn hl
  obtain ⟨a,ha⟩ := hl
  have hv (w : M) : Measurable (fun v => ψ.act v w) :=
    ψ.measurable.comp (measurable_id.prodMk measurable_const)
  refine ⟨(component_window h.measurable h.bound hu ha (hv _) (hv _)).trans h₁,?_⟩
  intro b hbb
  exact (component_window h.measurable h.bound hu (inter_subset_left.trans ha)
    ((hv _).comp (measurable_id.add measurable_const)) (hv _)).trans (h₂ b hbb)

/-- Real and imaginary parts. -/
theorem ComplexUnstableRegular.parts (h : V.ComplexUnstableRegular f K α) :
    V.UnstableRegular (fun x => (f x).re) K α ∧ V.UnstableRegular (fun x => (f x).im) K α :=
  ⟨h.component Complex.continuous_re Complex.abs_re_le_norm (fun x y => Complex.abs_re_le_norm (x-y)),
    h.component Complex.continuous_im Complex.abs_im_le_norm (fun x y => Complex.abs_im_le_norm (x-y))⟩

end
end Flows.Framework.YoungStructure.Realization
