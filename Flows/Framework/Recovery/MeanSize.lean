module

public import Flows.Framework.Recovery.MeanCorrection
public import Flows.Framework.Recovery.HeightSize

/-! # Integrated height norm of a mean -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}
open scoped RealInnerProductSpace

/-- Height pairing estimate.
The integral of the absolute product is bounded by the product
of the two height norms. -/
theorem height_product_le (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ s, |f s * g s|) ≤ heightSize f * heightSize g := by
  have he : (∫ s, |f s * g s|) = ⟪hf.norm.toLp _, hg.norm.toLp _⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.norm.coeFn_toLp,hg.norm.coeFn_toLp] with s hs ht
    rw [Real.inner_apply,hs,ht,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,mul_comm]
  rw [he,heightSize_eq hf,heightSize_eq hg]
  refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_eq ?_
  simp only [Lp.norm_toLp]
  rw [eLpNorm_norm (f := f),eLpNorm_norm (f := g)]
  · exact hg.aestronglyMeasurable
  · exact hf.aestronglyMeasurable

/-- Integrability of height norms.
A common square bound gives an integrable constant majorant. -/
theorem integrable_heightSize [IsFiniteMeasure μ] (hm : Measurable (uncurry F))
    (hb : ∀ z, HeightBound (F z) K) :
    Integrable (fun z => heightSize (F z)) μ := by
  refine (integrable_const K).mono' (measurable_heightSize hm).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ heightSize (F z) from Real.sqrt_nonneg _)]
  exact (hb z).size

/-- Pairing a family with a fixed height function.
Use the product measure and integrate the absolute product in
height first. This retains the individual height norms. -/
theorem height_family_pair [IsFiniteMeasure μ] (hm : Measurable (uncurry F))
    (hb : ∀ z, HeightBound (F z) K) (hg : Measurable g) (hl : MemLp g 2 volume) :
    (∫ s, (∫ z, F z s ∂μ) * g s) ≤ (∫ z, heightSize (F z) ∂μ) * heightSize g := by
  have hf (z : Z) : MemLp (F z) 2 volume :=
    (memLp_two_iff_integrable_sq
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr (hb z).2.1
  let P := fun p : Z × ℝ => F p.1 p.2 * g p.2
  have hp : Measurable P := hm.mul (hg.comp measurable_snd)
  have hi := (integrable_heightSize (μ := μ) hm hb).mul_const (heightSize g)
  have he (z : Z) : (∫ s, ‖P (z,s)‖) ≤ heightSize (F z) * heightSize g := by
    simpa only [P,Real.norm_eq_abs] using height_product_le (hf z) hl
  have hj : Integrable P (μ.prod volume) := by
    refine (integrable_prod_iff hp.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z => (hf z).integrable_mul hl,hi.mono'
        hp.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact he z
  have h := integral_mono hj.norm.integral_prod_left hi he
  rw [← integral_prod _ hj.norm,integral_mul_const] at h
  have hh := (integral_mono hj hj.norm (fun p => by rw [Real.norm_eq_abs]; exact le_abs_self _)).trans h
  rw [integral_prod_symm _ hj] at hh
  simpa only [P,integral_mul_const] using hh

/-- Height norm of the mean.
Pair the mean with itself and cancel one copy of its norm when positive. -/
theorem heightSize_mean (hμ : μ univ = 1) (hm : Measurable (uncurry F))
    (hb : ∀ z, HeightBound (F z) K) :
    heightSize (fun s => ∫ z, F z s ∂μ) ≤ ∫ z, heightSize (F z) ∂μ := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  let u := fun s => ∫ z, F z s ∂μ
  have hu : Measurable u := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hl := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
    (HeightBound.mean hμ hm hb).2.1
  by_cases h : 0 < heightSize u
  · apply le_of_mul_le_mul_right _ h
    change heightSize u * heightSize u ≤ _
    rw [← sq,heightSize,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simpa only [u,sq,heightSize] using height_family_pair (μ := μ) hm hb hu hl
  exact (le_of_not_gt h).trans (integral_nonneg fun _ => Real.sqrt_nonneg _)

end
end Flows.Framework
