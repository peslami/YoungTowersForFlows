module

public import Flows.Framework.Cancellation.ShortNorm

/-! # Height averages with square integrable bounds -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}
    {B : Z → ℝ} {a d K : ℝ}

/-- Variable bounds on the height lines.
Integrate the squared bound on the base before applying the
square estimate on almost every height section. -/
theorem HeightBound.variable_mean (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hb : ∀ z, HeightBound (F z) (B z)) (hi : Integrable (fun z => B z ^ 2) μ)
    (hK : 0 ≤ K) (hu : (∫ z, B z ^ 2 ∂μ) ≤ K^2) :
    HeightBound (fun s => ∫ z, F z s ∂μ) K := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let G := fun p : Z × ℝ => F p.1 p.2 ^ 2
  have hg : Measurable G := hm.pow_const _
  have hj : Integrable G (μ.prod volume) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z => (hb z).2.1,hi.mono'
        hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [G,Real.norm_of_nonneg (sq_nonneg _)] using (hb z).2.2
  have hd : ∀ᵐ s ∂(volume : Measure ℝ), (∫ z, F z s ∂μ)^2 ≤ ∫ z, G (z,s) ∂μ :=
    hj.prod_left_ae.mono fun s hs => height_mean_square hμ (fun z => F z s) hs
  have hf := hj.integral_prod_right.mono_nonneg
    (hm.stronglyMeasurable.integral_prod_left'.measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) hd
  refine ⟨hK,hf,(integral_mono_ae hf hj.integral_prod_right hd).trans ?_⟩
  rw [← integral_prod_symm G hj,integral_prod G hj]
  exact (integral_mono hj.integral_prod_left hi (fun z => (hb z).2.2)).trans hu

/-- Common exponential weight.
At fixed height the weight is constant in the base variable. -/
theorem WeightedHeight.variable_mean (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hb : ∀ z, WeightedHeight (F z) a d (B z)) (hi : Integrable (fun z => B z ^ 2) μ)
    (hK : 0 ≤ K) (hu : (∫ z, B z ^ 2 ∂μ) ≤ K^2) :
    WeightedHeight (fun s => ∫ z, F z s ∂μ) a d K := by
  have hw : Measurable (fun p : Z × ℝ => Real.exp (a*|p.2+d|)) := by fun_prop
  have h := HeightBound.variable_mean (F := fun z s => Real.exp (a*|s+d|)*F z s)
    hμ (hw.mul hm) hb hi hK hu
  simp only [integral_const_mul] at h
  exact h

/-- Integrability on the product.
A positive exponent converts the weighted bound to an integral
on each line, with a constant independent of the base point. -/
theorem WeightedHeight.variable_integrable (hμ : μ univ = 1) (ha : 0 < a)
    (hm : Measurable (uncurry F)) (hb : ∀ z, WeightedHeight (F z) a d (B z))
    (hB : Measurable B) (hi : Integrable (fun z => B z ^ 2) μ) :
    Integrable (uncurry F) (μ.prod volume) := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  obtain ⟨C,_,hc⟩ := WeightedHeight.integral ha
  have hh := ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  have hx (z) := hc (F z) _ _ (hm.comp (measurable_const.prodMk measurable_id)) (hb z)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun z => (hx z).1,(hh.const_mul C).mono'
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [uncurry,Real.norm_eq_abs] using (hx z).2

/-- Derivative of an average with variable bounds.
Use measurable slope representatives to form the primitive
and apply the squared bound to its derivative. -/
theorem SobolevLine.variable_mean (hμ : μ univ = 1) (ha : 0 < a) (hm : Measurable (uncurry F))
    (hf : ∀ z, WeightedHeight (F z) a d (B z)) (h : ∀ z, SobolevLine (F z))
    (hg : ∀ z, WeightedHeight (deriv (h z).value) a d (B z)) (hB : Measurable B)
    (hi₀ : Integrable (fun z => B z ^ 2) μ) (hK : 0 ≤ K) (hu₀ : (∫ z, B z ^ 2 ∂μ) ≤ K^2) :
    ∃ w : SobolevLine (fun s => ∫ z, F z s ∂μ), WeightedHeight (deriv w.value) a d K := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let D := fun z => slopeVersion (h z).value
  have hd : Measurable (uncurry D) := measurable_slope (measurable_value hm h)
  have he (z) : WeightedHeight (D z) a d (B z) := (hg z).congr (h z).slope_agrees.symm
  have hi := WeightedHeight.variable_integrable hμ ha hm hf hB hi₀
  have hj := WeightedHeight.variable_integrable hμ ha hd he hB hi₀
  obtain ⟨b,c,hw⟩ := mean_primitive hm hi h hj (fun z => (h z).slope_agrees)
  let G := fun s => ∫ z, D z s ∂μ
  let u := fun s => c + ∫ v in b..s, G v
  have hG : Integrable G := hj.integral_prod_right
  have hu : G =ᵐ[volume] deriv u :=
    (LocallyIntegrable.ae_hasDerivAt_integral hG.locallyIntegrable).mono fun s hs =>
      ((hs b).const_add c).deriv.symm
  have hb : WeightedHeight (deriv u) a d K := (WeightedHeight.variable_mean hμ hd he hi₀ hK hu₀).congr hu
  have hv : Measurable (fun s => ∫ z, F z s ∂μ) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  exact ⟨⟨u,hw,primitive_ac hG b c,
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
      ((WeightedHeight.variable_mean hμ hm hf hi₀ hK hu₀).ordinary ha.le hv).2.1,
    (memLp_two_iff_integrable_sq (measurable_deriv u).aestronglyMeasurable).mpr
      (hb.ordinary ha.le (measurable_deriv u)).2.1⟩,hb⟩


end
end Flows.Framework
