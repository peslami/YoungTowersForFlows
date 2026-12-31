module

public import Flows.Framework.Cancellation.EntryLine
public import Flows.Framework.Cancellation.VariableMean

/-! # Exponential height bounds under a change of origin -/

@[expose] public section
open MeasureTheory
namespace Flows.Framework
noncomputable section
variable {f : ℝ → ℝ} {a d K : ℝ}

/-- Weight at the original height.
The triangle inequality bounds the exponential at height `s` by
the exponential at height `s+d` times a factor depending only
on the displacement `d`. -/
theorem WeightedHeight.recenter (hm : Measurable f) (hf : WeightedHeight f a d K)
    (ha : 0 ≤ a) : WeightedHeight f a 0 (Real.exp (a*|d|)*K) := by
  have hu := HeightBound.scale (u := fun s => Real.exp (a*|s+d|)*f s) hf
    (a := Real.exp (a*|d|)) (L := Real.exp (a*|d|)*K)
    (by rw [abs_of_pos (Real.exp_pos _)])
  refine HeightBound.majorize (by fun_prop) hu.2.1 (fun s => ?_) hu.1 hu.2.2
  have hs := abs_sub (s+d) d
  rw [add_sub_cancel_right,add_comm |s+d|] at hs
  simp only [add_zero,← mul_assoc,← Real.exp_add,mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr ?_) 2) (sq_nonneg _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hs ha

/-- Translated profile at a fixed origin.
Translate the profile by `v` and then return the center of the
weight to zero. -/
theorem WeightedHeight.translate_zero (hf : WeightedHeight f a 0 K) (hm : Measurable f)
    (ha : 0 ≤ a) (v : ℝ) :
    WeightedHeight (fun s => f (s+v)) a 0 (Real.exp (a*|v|)*K) := by
  have hshift : Measurable (fun s => f (s+v)) := hm.comp (measurable_id.add measurable_const)
  simpa only [add_zero] using (hf.translate v).recenter hshift ha

/-- Translated derivative at a fixed origin.
Translate the Sobolev representative as well as the profile.
The derivative incurs the same factor as the profile. -/
theorem SobolevLine.translated_weight_zero (h : SobolevLine f)
    (hg : WeightedHeight (deriv h.value) a 0 K) (ha : 0 ≤ a) (v : ℝ) :
    ∃ k : SobolevLine (fun s => f (s+v)),
      WeightedHeight (deriv k.value) a 0 (Real.exp (a*|v|)*K) := by
  obtain ⟨k,hk⟩ := h.translated_weight hg v
  exact ⟨k,by simpa only [add_zero] using hk.recenter (measurable_deriv _) ha⟩

/-- Profile after subtracting the origin shift.
The passage to unstable heights subtracts the shift `v` from
the argument of the stable profile. -/
theorem WeightedHeight.sub_zero_weight (hf : WeightedHeight f a 0 K) (hm : Measurable f)
    (ha : 0 ≤ a) (v : ℝ) :
    WeightedHeight (fun s => f (s-v)) a 0 (Real.exp (a*|v|)*K) := by
  simpa only [sub_eq_add_neg,abs_neg] using hf.translate_zero hm ha (-v)

/-- Derivative after subtracting the origin shift.
Apply the translated derivative bound with the negative shift. -/
theorem SobolevLine.sub_zero_weight (h : SobolevLine f)
    (hg : WeightedHeight (deriv h.value) a 0 K) (ha : 0 ≤ a) (v : ℝ) :
    ∃ k : SobolevLine (fun s => f (s-v)),
      WeightedHeight (deriv k.value) a 0 (Real.exp (a*|v|)*K) := by
  rw [show (fun s => f (s-v)) = fun s => f (s + -v) by simp only [sub_eq_add_neg]]
  have hu := h.translated_weight_zero hg ha (-v)
  rw [abs_neg] at hu
  exact hu

end
end Flows.Framework
