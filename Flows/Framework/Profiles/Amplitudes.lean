module

public import Flows.Framework.Profiles.ProfileShift

/-! # Amplitudes on unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section

/-- Height integral on a bounded interval.
The squared height integral is at most one. Integrate a quadratic
inequality with the square root of the interval length as weight. -/
theorem HeightBound.unit_integral {v : ℝ → ℝ} (h : HeightBound v 1)
    (hm : Measurable v) (hr : 0 < R) (hs : ∀ s, R ≤ |s| → v s = 0) :
    (∫ s, |v s|) ≤ Real.sqrt (2*R) := by
  let d := Real.sqrt (2*R)
  have hd : 0 < d := by unfold d; positivity
  have he : d^2 = 2*R := Real.sq_sqrt (by positivity)
  let w : ℝ → ℝ := (Icc (-R) R).indicator 1
  have hw : Integrable w := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp [Real.volume_Icc]))
  have hi : (∫ s, w s) = 2*R := by
    unfold w
    rw [integral_indicator_one measurableSet_Icc,
      Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have hb (s : ℝ) : 2*d*|v s| ≤ d^2 * v s^2 + w s := by
    by_cases e : s ∈ Icc (-R) R
    · simp only [w,indicator_of_mem e,Pi.one_apply]
      have ht := sq_nonneg (d*|v s|-1)
      rw [sub_sq,mul_pow,sq_abs] at ht
      linarith
    have ha : R ≤ |s| := le_of_not_gt fun h => e (abs_le.mp h.le)
    simp [w,e,hs s ha]
  have hu := (h.integral hm one_pos (le_max_left 1 R)
    (fun s ha => hs s ((le_max_right _ R).trans ha))).1
  have ht := integral_mono (hu.abs.const_mul (2*d)) ((h.2.1.const_mul (d^2)).add hw) hb
  simp only [Pi.add_apply,integral_const_mul,integral_add (h.2.1.const_mul _) hw,hi] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  change _ ≤ 2*d*d
  nlinarith [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg d)]

variable [MetricSpace X]

/-- Definition 5.1 (Amplitude). The two uniform bounds are chosen
jointly so their sum is at most one. The unit radius gives a unit
amplitude. -/
def Profile.Amplitude (u : Profile X Y) (γ R : ℝ) : Prop :=
  (∀ x s, R ≤ |s| → u.value x s = 0) ∧ ∃ A B : ℝ,
    0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧ (∀ x, HeightBound (u.value x) A) ∧
    ∀ x z, HeightBound (fun s => u.value x s - u.value z s) (B * dist x z ^ γ)

/-- Unit height bound. Drop the nonnegative
contribution of the variation along the plaque. -/
theorem Profile.Amplitude.height (h : u.Amplitude γ R) (x : X) : HeightBound (u.value x) 1 := by
  obtain ⟨_,A,B,_,hb,he,hu,_⟩ := h
  exact (hu x).mono (by linarith)

end
end Flows.Framework
