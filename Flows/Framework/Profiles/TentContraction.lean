module

public import Flows.Framework.Profiles.TentSquare
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Contraction and approximation of height functions -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Uniform bounds under averaging.
After the square estimate, interchange height and translation. -/
theorem tent_bound {F : ℝ → ℝ → ℝ} {K : ℝ} (hr : 0 < r)
    (hm : Measurable (uncurry F)) (hb : ∀ v, |v| < r → HeightBound (fun s => F s v) K) :
    HeightBound (fun s => ∫ v, tent r v * F s v) K := by
  let G := fun p : ℝ × ℝ => tent r p.2 * F p.1 p.2 ^ 2
  let u := fun s => ∫ v, tent r v * F s v
  obtain ⟨hi,he⟩ := tent_majorant hr hm hb
  have hw : StronglyMeasurable u :=
    (((continuous_tent r).measurable.comp measurable_snd).mul hm).stronglyMeasurable.integral_prod_right'
  have hd : ∀ᵐ s ∂(volume : Measure ℝ), u s ^ 2 ≤ ∫ v, G (s,v) :=
    hi.prod_right_ae.mono fun s hs => tent_square hr (F s) hs
  have hj : Integrable (fun s => u s ^ 2) :=
    hi.integral_prod_left.mono' (hw.measurable.pow_const _).aestronglyMeasurable
      (hd.mono fun s hs => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs)
  rw [integral_prod _ hi] at he
  exact ⟨(hb 0 (by simpa using hr)).1,hj,(integral_mono_ae hj hi.integral_prod_left hd).trans he⟩

/-- Translation form. Reflect the integration
variable about half the evaluation height. -/
theorem tent_translations (r s : ℝ) (f : ℝ → ℝ) :
    tentAverage r f s = ∫ v, tent r v * f (s-v) := by
  rw [tentAverage,← integral_sub_left_eq_self (fun t => tent r (s-t)*f t) volume s]
  simp only [sub_sub_cancel]

/-- Height contraction. Translations preserve
the squared height integral. -/
theorem HeightBound.average {K : ℝ} (hf : HeightBound f K) (hm : Measurable f)
    (hr : 0 < r) : HeightBound (tentAverage r f) K := by
  have he : tentAverage r f = fun s => ∫ v, tent r v * f (s-v) :=
    funext fun s => tent_translations r s f
  rw [he]
  exact tent_bound (F := fun s v => f (s-v)) hr (hm.comp (measurable_fst.sub measurable_snd))
    (fun v _ => hf.translated (a := v) (Eventually.of_forall fun _ => rfl))

/-- Approximation by translations.
A uniform bound on small translation differences also bounds
the error of smoothing at that width. -/
theorem tent_error {K : ℝ} (hf : LocallyIntegrable f volume) (hm : Measurable f)
    (hr : 0 < r) (hb : ∀ v, |v| < r → HeightBound (fun s => f (s-v) - f s) K) :
    HeightBound (fun s => tentAverage r f s - f s) K := by
  have he (s : ℝ) : tentAverage r f s - f s = ∫ v, tent r v * (f (s-v) - f s) := by
    have hi : Integrable (fun v => tent r v * f (s-v)) := by
      have h := (volume.measurePreserving_sub_left s).integrable_comp_of_integrable
        (tent_product hf r s)
      simpa only [comp_def,sub_sub_cancel] using h
    simp only [mul_sub]
    rw [integral_sub hi ((tent_integrable r).mul_const _),integral_mul_const,
      tent_area hr,one_mul,tent_translations]
  simp_rw [he]
  exact tent_bound (F := fun s v => f (s-v) - f s) hr
    ((hm.comp (measurable_fst.sub measurable_snd)).sub (hm.comp measurable_fst)) hb

end
end Flows.Framework
