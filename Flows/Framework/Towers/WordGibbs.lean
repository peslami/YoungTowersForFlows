module

public import Flows.Framework.Towers.WordCover

/-! # Gibbs identities along a word

The last departure is imposed by restricting the test for the
shorter word. The word right inverse converts this restriction
into the last one-step strip.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
namespace StripLaw
variable [MeasurableSpace X] {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {q : ι → X → ℝ} {μ : Measure X} (g : StripLaw B q F A μ)
include g

/-- Word change of variables. Each factor in the
weight is evaluated at the future reached by the preceding inverses. -/
theorem word_change (w : List ι) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in wordStrip F A w, f x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (weight B q w x) * f (B.back w x) ∂μ := by
  induction w generalizing f with
  | nil => simp [wordStrip,weight,BranchData.back]
  | cons i w ih =>
    let T := F^[w.length] ⁻¹' A i
    have ht : MeasurableSet T := (g.invariant.measurable.iterate _) (g.sets i)
    let u := fun x => ENNReal.ofReal (weight B q w x) * f (B.back w x)
    have hu : Measurable u :=
      (weight_measurable B q g.inverse g.measurable w).ennreal_ofReal.mul
        (hf.comp (g.back_measurable w))
    have he (x : X) : ENNReal.ofReal (weight B q w x) * T.indicator f (B.back w x) =
        (A i).indicator u x := by
      have hm : B.back w x ∈ T ↔ x ∈ A i := by rw [mem_preimage,g.word_right]
      by_cases h : x ∈ A i
      · rw [indicator_of_mem (hm.mpr h),indicator_of_mem h]
      · rw [indicator_of_notMem (mt hm.mp h),indicator_of_notMem h,mul_zero]
    rw [wordStrip,← Measure.restrict_restrict ht,← lintegral_indicator ht,
      ih _ (hf.indicator ht)]
    simp_rw [he]
    rw [lintegral_indicator (g.sets i),g.change i u hu]
    apply lintegral_congr
    intro x
    rw [weight,ENNReal.ofReal_mul (g.positive i x).le,mul_assoc]
    rfl

end StripLaw
end Flows.Framework
