module

public import Flows.Framework.Cancellation.EntryBlock

/-! # Recovering a product norm from the interval integral and translate differences -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SFinite m] {b A : ℝ}

/-- Integrated square of a family of differences.
Integrate over the increments last. A common bound on their
square integrals gives the required product integrability. -/
theorem interval_family_square {F : Z → ℝ → ℝ} (hb : 0 < b)
    (hm : Measurable (uncurry F))
    (hf : ∀ t ∈ Ioc 0 b, Integrable (fun z => F z t ^ 2) m ∧
      (∫ z, F z t ^ 2 ∂m) ≤ A^2) :
    Integrable (fun z => ∫ t in Ioc 0 b, F z t ^ 2) m ∧
    (∫ z, (∫ t in Ioc 0 b, F z t ^ 2) ∂m) ≤ b * A^2 ∧
    ∀ᵐ z ∂m, IntegrableOn (fun t => F z t ^ 2) (Ioc 0 b) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 b)
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hs : ∀ᵐ t ∂ν, t ∈ Ioc 0 b := ae_restrict_mem measurableSet_Ioc
  let G := fun p : Z × ℝ => F p.1 p.2 ^ 2
  have hg : Measurable G := hm.pow_const _
  have hn (p : Z × ℝ) : 0 ≤ G p := sq_nonneg _
  have hi : Integrable G (m.prod ν) := by
    refine (integrable_prod_iff' hg.aestronglyMeasurable).mpr
      ⟨hs.mono fun t ht => (hf t ht).1,(integrable_const (A^2)).mono'
        hg.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [hs] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_of_nonneg (hn _)] using (show (∫ z, G (z,t) ∂m) ≤ A^2 from (hf t ht).2)
  refine ⟨hi.integral_prod_left,?_,hi.prod_right_ae⟩
  change (∫ z, ∫ t, G (z,t) ∂ν ∂m) ≤ _
  rw [← integral_prod G hi,integral_prod_symm G hi]
  apply (integral_mono_ae hi.integral_prod_right (integrable_const (A^2))
    (hs.mono fun t ht => (hf t ht).2)).trans_eq
  unfold ν
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hb.le]

/-- Pointwise comparison with the interval integral.
Subtract the translates inside the interval integral, then
estimate its square by the integral of squared differences. -/
theorem block_comparison {f : ℝ → ℝ} (hm : Measurable f) (hb : 0 < b) (s : ℝ)
    (hi : IntegrableOn (fun t => (f s - f (s+t)) ^ 2) (Ioc 0 b)) :
    b^2 * f s ^ 2 ≤ 2 * heightBlock b f s ^ 2 +
      2*b * ∫ t in Ioc 0 b, (f s - f (s+t)) ^ 2 := by
  have ht : Measurable (fun t => f s - f (s+t)) :=
    measurable_const.sub (hm.comp (measurable_const.add measurable_id))
  have hd := ((memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hc : IntegrableOn (fun _ => f s) (Ioc 0 b) := integrableOn_const (by simp [Real.volume_Ioc])
  have hf : IntegrableOn (fun t => f (s+t)) (Ioc 0 b) := by
    simpa only [Pi.sub_def,sub_sub_cancel] using hc.sub hd
  have he := interval_square hb hd hi
  rw [integral_sub hc hf,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hb.le] at he
  unfold heightBlock
  nlinarith [sq_nonneg (b*f s - 2*(∫ t in Ioc 0 b, f (s+t)))]

/-- Product estimate.
Integrate the comparison with the interval integral.
Here A bounds each translate difference in product norm
and L bounds the unnormalized interval integral. -/
theorem product_block_bound {F : Z → ℝ → ℝ} {L : ℝ}
    (hm : Measurable (uncurry F)) (hi : Integrable (fun z => uncurry F z ^ 2) (m.prod volume))
    (hb : 0 < b) (ha : 0 ≤ A)
    (hj : Integrable (fun z => heightBlock b (F z.1) z.2 ^ 2) (m.prod volume))
    (hl : productHeight m (fun z => heightBlock b (F z)) ≤ L)
    (hd : ∀ t ∈ Ioc 0 b, Integrable (fun z => (F z.1 z.2 - F z.1 (z.2+t)) ^ 2) (m.prod volume) ∧
      (∫ z, (F z.1 z.2 - F z.1 (z.2+t)) ^ 2 ∂m.prod volume) ≤ A^2) :
    productHeight m F ≤ 2*(L/b + A) := by
  let D := fun (z : Z × ℝ) t => F z.1 z.2 - F z.1 (z.2+t)
  have hw : Measurable (uncurry D) := (hm.comp measurable_fst).sub
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd)))
  obtain ⟨hk,he,hs⟩ := interval_family_square hb hw hd
  have ht := integral_mono_ae (hi.const_mul (b^2)) ((hj.const_mul 2).add (hk.const_mul (2*b)))
    (hs.mono fun z hz => block_comparison
      (show Measurable (F z.1) from hm.comp (measurable_const.prodMk measurable_id)) hb z.2 hz)
  simp only [Pi.add_apply] at ht
  rw [integral_const_mul,integral_add (hj.const_mul _) (hk.const_mul _),
    integral_const_mul,integral_const_mul] at ht
  obtain ⟨hl₀,hl₂⟩ := Real.sqrt_le_iff.mp hl
  change (∫ z, heightBlock b (F z.1) z.2 ^ 2 ∂m.prod volume) ≤ L^2 at hl₂
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  rw [← mul_pow,show b*(2*(L/b+A)) = 2*(L+b*A) by field_simp]
  exact ht.trans (by
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*b by positivity)
    nlinarith [sq_nonneg (L+b*A),mul_nonneg hl₀ (mul_nonneg hb.le ha)])

end
end Flows.Framework
