module

public import Flows.Framework.Mixing.ProfileScaling

/-! # Translates of the interval used to thicken a plaque -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Thickening
variable {δ ξ v : ℝ}

/-- Height window. The interval is centered
at a and has radius δ. Its endpoints have zero Lebesgue measure. -/
noncomputable def window (a δ : ℝ) : ℝ → ℝ := (Icc (a-δ) (a+δ)).indicator 1

/-- Window integral. The center does not affect
the mass. -/
theorem window_integral (a : ℝ) (hd : 0 ≤ δ) :
    Integrable (window a δ) ∧ (∫ s, window a δ s) = 2*δ := by
  constructor
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc]))
  · rw [window,integral_indicator_one measurableSet_Icc,Measure.real,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring

/-- Squared translation difference. A change of
membership requires proximity to an endpoint. The union of the
two windows gives a second bound for large translations. -/
theorem window_difference (δ v s : ℝ) :
    (window 0 δ s - window 0 δ (s-v)) ^ 2 ≤ window (-δ) |v| s + window δ |v| s ∧
    (window 0 δ s - window 0 δ (s-v)) ^ 2 ≤ window 0 δ s + window v δ s := by
  have hz (a r : ℝ) : 0 ≤ window a r s := by
    unfold window
    simp only [indicator,Pi.one_apply]
    split <;> norm_num
  have he : window 0 δ (s-v) = window v δ s := by
    have h : s-v ∈ Icc (0-δ) (0+δ) ↔ s ∈ Icc (v-δ) (v+δ) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    simp only [window,indicator,h,Pi.one_apply]
  rw [he]
  have hb : window 0 δ s ≠ window v δ s →
      1 ≤ window (-δ) |v| s + window δ |v| s := by
    intro hn
    by_cases h : s ∈ Icc (-δ-|v|) (-δ+|v|)
    · exact le_add_of_le_of_nonneg (by simp [window,h]) (hz _ _)
    by_cases k : s ∈ Icc (δ-|v|) (δ+|v|)
    · exact le_add_of_nonneg_of_le (hz _ _) (by simp [window,k])
    exfalso
    apply hn
    have hiff : s ∈ Icc (0-δ) (0+δ) ↔ s ∈ Icc (v-δ) (v+δ) := by
      simp only [mem_Icc] at h k ⊢
      have := le_abs_self v
      have := neg_le_abs v
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> by_contra! <;>
        first | solve | apply h; constructor <;> linarith
              | solve | apply k; constructor <;> linarith
    simp only [window,indicator,hiff,Pi.one_apply]
  have hw (a : ℝ) : window a δ s = 0 ∨ window a δ s = 1 := by
    simp only [window,indicator,Pi.one_apply]
    split <;> simp
  have hpos := add_nonneg (hz (-δ) |v|) (hz δ |v|)
  rcases hw 0 with h | h <;> rcases hw v with k | k <;> norm_num [h,k] at hb ⊢ <;> assumption

/-- Integrated translation difference. Use the
nearer of the two bounds before taking the square root. -/
theorem window_translation (hd : 0 < δ) (v : ℝ) :
    Integrable (fun s => (window 0 δ s - window 0 δ (s-v))^2) ∧
    (∫ s, (window 0 δ s - window 0 δ (s-v))^2) ≤ 4 * min δ |v| := by
  have hw (a r : ℝ) : Measurable (window a r) :=
    measurable_const.indicator measurableSet_Icc
  have ha := window_integral (-δ) (abs_nonneg v)
  have hb := window_integral δ (abs_nonneg v)
  have h₀ := window_integral 0 hd.le
  have hv := window_integral v hd.le
  let u := fun s => (window 0 δ s - window 0 δ (s-v))^2
  have hm : Measurable u :=
    ((hw _ _).sub ((hw _ _).comp (measurable_id.sub measurable_const))).pow_const _
  have hi : Integrable u := (ha.1.add hb.1).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (window_difference δ v s).1)
  refine ⟨hi,?_⟩
  have h₁ := integral_mono hi (ha.1.add hb.1) (fun s => (window_difference δ v s).1)
  have h₂ := integral_mono hi (h₀.1.add hv.1) (fun s => (window_difference δ v s).2)
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_add ha.1 hb.1,ha.2,hb.2] at h₁
  rw [integral_add h₀.1 hv.1,h₀.2,hv.2] at h₂
  change (∫ s, u s) ≤ _
  rcases le_total δ |v| with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

end Flows.Framework.Thickening
