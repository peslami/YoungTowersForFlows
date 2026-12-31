module

public import Flows.Framework.Mixing.HeightWindow

/-! # Squared height estimates on short intervals -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {u w : ℝ → ℝ} {K L A a b v α : ℝ}
noncomputable section

/-- Integrated majorant. A measurable function
inherits a height bound from a majorant of its square. -/
theorem HeightBound.majorize (hm : Measurable u) (hw : Integrable w)
    (h : ∀ s, u s ^ 2 ≤ w s) (hk : 0 ≤ K) (hi : (∫ s, w s) ≤ K^2) :
    HeightBound u K := by
  have hu : Integrable (fun s => u s ^ 2) :=
    hw.mono' (hm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h s)
  exact ⟨hk,hu,(integral_mono hu hw h).trans hi⟩

/-- Addition. Bound the square of the sum
by twice the sum of the squares. -/
theorem HeightBound.add_bound (hu : HeightBound u K) (hw : HeightBound w L)
    (hm : Measurable u) (hn : Measurable w) (ha : 2*(K+L) ≤ A) :
    HeightBound (fun s => u s + w s) A := by
  have hk := hu.1
  have hl := hw.1
  refine HeightBound.majorize (hm.add hn) ((hu.2.1.add hw.2.1).const_mul 2)
    (fun s => ?_) (by linarith) ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (u s - w s)]
  simp only [Pi.add_apply,integral_const_mul,integral_add hu.2.1 hw.2.1]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ha 2)
  nlinarith [hu.2.2,hw.2.2,mul_nonneg hk hl]

/-- Translated representative. Translation of height
and changes on null sets preserve the bound. -/
theorem HeightBound.translated (hu : HeightBound u K)
    (h : ∀ᵐ s ∂(volume : Measure ℝ), w s = u (s-a)) : HeightBound w K := by
  have he : (fun s => w s ^ 2) =ᵐ[volume] fun s => u (s-a) ^ 2 :=
    h.mono fun _ e => congrArg (· ^ 2) e
  refine ⟨hu.1,((measurePreserving_sub_right volume a).integrable_comp_of_integrable
    hu.2.1).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_sub_right_eq_self (fun s => u s ^ 2)]
  exact hu.2.2

/-- Unit interval. The truncation may be empty. -/
theorem short_height (hm : Measurable u) (hb : ∀ s, |u s| ≤ K)
    (hl : b-a ≤ 1) : HeightBound ((Ioo a b).indicator u) K := by
  have hk := (abs_nonneg _).trans (hb 0)
  have hi : Integrable ((Ioo a b).indicator (fun _ => K^2)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp [Real.volume_Ioo]))
  refine HeightBound.majorize (hm.indicator measurableSet_Ioo) hi (fun s => ?_) hk ?_
  · by_cases h : s ∈ Ioo a b
    · simpa [h] using pow_le_pow_left₀ (abs_nonneg _) (hb s) 2
    simp [h]
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal']
  exact max_le hl zero_le_one

end
end Flows.Framework
