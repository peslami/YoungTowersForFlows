module

public import Flows.Framework.Plaques.HeightEstimates
public import Flows.Framework.Mixing.ProfileScaling

/-! # Exponential height weights for recovery -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}

/-- For Lemma 6.7. Translated weighted height bound.
At displacement `d` use the weighted coordinate `s+d` and
integrate the square against Lebesgue measure in `s`. -/
def WeightedHeight (f : ℝ → ℝ) (a d K : ℝ) : Prop :=
  HeightBound (fun s => Real.exp (a*|s+d|)*f s) K

namespace WeightedHeight

/-- Moving the weighted coordinate.
Translating the height argument adds the translation to the
displacement without changing the bound. -/
theorem translate (h : WeightedHeight f a d K) (v : ℝ) :
    WeightedHeight (fun s => f (s+v)) a (v+d) K := by
  unfold WeightedHeight at *
  apply h.translated (a := -v)
  exact Eventually.of_forall fun s => by simp [add_assoc]

/-- Removing the weight.
The ordinary height norm is bounded by the weighted norm. -/
theorem ordinary (h : WeightedHeight f a d K) (ha : 0 ≤ a) (hm : Measurable f) :
    HeightBound f K := by
  refine HeightBound.majorize hm h.2.1 (fun s => ?_) h.1 h.2.2
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀
    (Real.one_le_exp_iff.mpr (by positivity)))

/-- Shifted tail.
Outside the central interval the weight pays for the distance
to its boundary, with a loss determined by the displacement. -/
theorem tail (h : WeightedHeight f a d K) (hm : Measurable f)
    (hc : 0 ≤ c) (ha : c ≤ a) (hd : 0 ≤ d) (b : ℝ) :
    HeightBound ({s : ℝ | b ≤ |s|}.indicator f) (Real.exp (c*(d-b))*K) := by
  have he := HeightBound.scale (u := fun s => Real.exp (a*|s+d|)*f s) h
    (a := Real.exp (c*(d-b))) (L := Real.exp (c*(d-b))*K)
    (by rw [abs_of_pos (Real.exp_pos _)])
  refine HeightBound.majorize (hm.indicator (measurableSet_le measurable_const continuous_abs.measurable))
    he.2.1 (fun s => ?_) he.1 he.2.2
  dsimp only
  by_cases hs : b ≤ |s|
  · rw [indicator_of_mem (show s ∈ {s : ℝ | b ≤ |s|} from hs),
        ← mul_assoc,← Real.exp_add,mul_pow]
    refine le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (Real.one_le_exp_iff.mpr ?_))
    have ht := abs_sub (s+d) d
    rw [add_sub_cancel_right,abs_of_nonneg hd] at ht
    linarith [mul_le_mul_of_nonneg_left (hs.trans ht) hc,
      mul_le_mul_of_nonneg_right ha (abs_nonneg (s+d))]
  rw [indicator_of_notMem (show s ∉ {s : ℝ | b ≤ |s|} from hs),zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end WeightedHeight
end
end Flows.Framework
