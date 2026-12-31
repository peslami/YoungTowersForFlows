module

public import Flows.Framework.Recovery.MeanLimit
public import Flows.Framework.Recovery.HeightSize

/-! # Averaging height profiles against a normalized measure -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}

/-- Square of the integral.
Use the affine lower bound for the square at the integral. -/
theorem height_mean_square (hμ : μ univ = 1) (u : Z → ℝ)
    (hi : Integrable (fun z => u z ^ 2) μ) :
    (∫ z, u z ∂μ)^2 ≤ ∫ z, u z ^ 2 ∂μ := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  by_cases hu : Integrable u μ
  · let m := ∫ z, u z ∂μ
    have h := integral_mono ((hu.const_mul (2*m)).sub (integrable_const (m^2)))
      hi (fun z => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (u z-m)])
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hu.const_mul _) (integrable_const _),integral_const_mul] at h
    simp [integral_const,Measure.real,hμ,m] at h
    linarith
  rw [integral_undef hu,zero_pow (by decide : 2 ≠ 0)]
  exact integral_nonneg fun z => sq_nonneg _

/-- Square integrability of a bounded family.
Integrate the common square bound over a base of mass one. -/
theorem HeightBound.family_square (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hb : ∀ z, HeightBound (F z) K) :
    Integrable (fun p => uncurry F p ^ 2) (μ.prod volume) ∧
    (∫ p, uncurry F p ^ 2 ∂μ.prod volume) ≤ K^2 := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let G := fun p : Z × ℝ => F p.1 p.2 ^ 2
  have hg : Measurable G := hm.pow_const _
  have hi : Integrable G (μ.prod volume) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z => (hb z).2.1,(integrable_const (K^2)).mono'
        hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [G,Real.norm_of_nonneg (sq_nonneg _)] using (hb z).2.2
  have he : (∫ p, G p ∂μ.prod volume) ≤ K^2 := by
    rw [integral_prod G hi]
    exact (integral_mono hi.integral_prod_left (integrable_const (K^2))
      (fun z => (hb z).2.2)).trans_eq (by simp [integral_const,Measure.real,hμ])
  exact ⟨hi,he⟩

/-- Uniform height bound for a mean.
Integrate the squared profiles over the product measure, then
apply the square estimate on almost every height section. -/
theorem HeightBound.mean (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hb : ∀ z, HeightBound (F z) K) :
    HeightBound (fun s => ∫ z, F z s ∂μ) K := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let G := fun p : Z × ℝ => F p.1 p.2 ^ 2
  obtain ⟨hi,he⟩ := HeightBound.family_square hμ hm hb
  change (∫ p, G p ∂μ.prod volume) ≤ K^2 at he
  have hd : ∀ᵐ s ∂(volume : Measure ℝ), (∫ z, F z s ∂μ)^2 ≤ ∫ z, G (z,s) ∂μ :=
    hi.prod_left_ae.mono fun s hs => height_mean_square hμ (fun z => F z s) hs
  have hj : Integrable (fun s => (∫ z, F z s ∂μ)^2) :=
    hi.integral_prod_right.mono'
      (hm.stronglyMeasurable.integral_prod_left'.measurable.pow_const _).aestronglyMeasurable
      (hd.mono fun _ hs => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs)
  rw [integral_prod_symm G hi] at he
  obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (show μ univ ≠ 0 by simp [hμ])
  exact ⟨(hb z).1,hj,(integral_mono_ae hj hi.integral_prod_right hd).trans he⟩

/-- Common translated weight.
For a fixed height the weight factors out of the integral. -/
theorem WeightedHeight.mean (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hb : ∀ z, WeightedHeight (F z) a d K) :
    WeightedHeight (fun s => ∫ z, F z s ∂μ) a d K := by
  have hw : Measurable (fun p : Z × ℝ => Real.exp (a*|p.2+d|)) := by fun_prop
  have h := HeightBound.mean (F := fun z s => Real.exp (a*|s+d|)*F z s)
    hμ (hw.mul hm) hb
  simp only [integral_const_mul] at h
  exact h

/-- Deviation from the mean.
Assume the same weighted bound for the difference from every
profile. Integrability on the product justifies subtraction at
almost every height. -/
theorem WeightedHeight.deviation (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (μ.prod volume)) (hf : Measurable f)
    (hb : ∀ z, WeightedHeight (fun s => f s - F z s) a d K) :
    WeightedHeight (fun s => f s - ∫ z, F z s ∂μ) a d K := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have h := WeightedHeight.mean (F := fun z s => f s - F z s)
    hμ ((hf.comp measurable_snd).sub hm) hb
  unfold WeightedHeight at *
  apply h.translated (a := 0)
  filter_upwards [hi.prod_left_ae] with s hs
  change Integrable (fun z => F z s) μ at hs
  rw [sub_zero,integral_sub (integrable_const _) hs]
  simp [integral_const,Measure.real,hμ]

end
end Flows.Framework
