module

public import Flows.Framework.Cancellation.GapStep
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Triangle inequality for the stopped gap -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
noncomputable section
variable {A : Type*} [MeasurableSpace A] {m : Measure A} {F G H U W : A → ℝ → ℝ}

/-- Real second norm.
Identify the height norm with the real norm on the product. -/
theorem productHeight_lp (hf : Measurable (uncurry F)) :
    productHeight m F = lpNorm (uncurry F) 2 (m.prod volume) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable,productHeight,Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs,sq_abs]

/-- Norm at a stopping set.
Restriction of the pair measure keeps the full height line. -/
theorem productHeight_stop [IsFiniteMeasure m] {S : Set A}
    (hs : MeasurableSet S) (hf : Measurable (uncurry F)) :
    productHeight (m.restrict S) F =
      lpNorm ((S ×ˢ (univ : Set ℝ)).indicator (uncurry F)) 2 (m.prod volume) := by
  have ht : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hs.prod MeasurableSet.univ
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (hf.indicator ht).aestronglyMeasurable,productHeight,Real.sqrt_eq_rpow]
  have he : (m.restrict S).prod (volume : Measure ℝ) = (m.prod volume).restrict (S ×ˢ univ) := by
    simpa using Measure.prod_restrict (μ := m) (ν := (volume : Measure ℝ)) S univ
  have hw : (fun x => ((S ×ˢ (univ : Set ℝ)).indicator (uncurry F) x)^2) =
      (S ×ˢ univ).indicator (fun x => uncurry F x ^ 2) := by
    funext x
    by_cases hx : x.1 ∈ S <;> simp [indicator,hx]
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,hw,
    integral_indicator ht,he,one_div]

/-- Stopped triangle inequality.
The recurrence holds almost everywhere in height for each
pair. Measurability gives the equality on the product. -/
theorem productHeight_step [IsFiniteMeasure m] {S : Set A} (hs : MeasurableSet S)
    (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G))
    (hh : Measurable (uncurry H)) (hu : Measurable (uncurry U)) (hw : Measurable (uncurry W))
    (hi : Integrable (fun x => uncurry F x ^ 2) (m.prod volume))
    (hj : Integrable (fun x => uncurry G x ^ 2) (m.prod volume))
    (hk : Integrable (fun x => uncurry H x ^ 2) (m.prod volume))
    (hl : Integrable (fun x => uncurry U x ^ 2) (m.prod volume))
    (he : ∀ p, ∀ᵐ s ∂(volume : Measure ℝ), F p s = S.indicator F p s +
      (G p s + (H p s + (U p s - W p s)))) :
    productHeight m F ≤ productHeight (m.restrict S) F +
      (productHeight m G + (productHeight m H + (productHeight m U + productHeight m W))) := by
  let T := S ×ˢ (univ : Set ℝ)
  have ht : MeasurableSet T := hs.prod MeasurableSet.univ
  let R := T.indicator (uncurry F) + (uncurry G + (uncurry H + (uncurry U - uncurry W)))
  have hr : Measurable R := (hf.indicator ht).add (hg.add (hh.add (hu.sub hw)))
  have hx : uncurry F =ᵐ[m.prod volume] R := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hr)).mpr
    refine Eventually.of_forall fun p => (he p).mono fun s hy => ?_
    by_cases hp : p ∈ S <;> simpa [R,T,indicator,hp] using hy
  have hn : productHeight m F = lpNorm R 2 (m.prod volume) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hr.aestronglyMeasurable,productHeight,Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,one_div]
    rw [integral_congr_ae (hx.mono fun _ h => congrArg (· ^ 2) h)]
  rw [hn,productHeight_stop hs hf,productHeight_lp hg,productHeight_lp hh,
    productHeight_lp hu,productHeight_lp hw]
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine (lpNorm_add_le (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi).indicator
    ht.nullMeasurableSet) hp).trans (add_le_add le_rfl ?_)
  refine (lpNorm_add_le ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hj) hp).trans
    (add_le_add le_rfl ?_)
  refine (lpNorm_add_le ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr hk) hp).trans
    (add_le_add le_rfl ?_)
  exact lpNorm_sub_le ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hl) hp

end
end Flows.Framework
