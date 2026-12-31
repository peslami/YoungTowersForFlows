module

public import Flows.Framework.Cancellation.VisitEndpoints

/-! # Comparing a variable translation to fixed increments -/

@[expose] public section
open MeasureTheory Filter Set Function
namespace Flows.Framework
noncomputable section
variable {f : ℝ → ℝ} {K b d : ℝ}

/-- Squared translate difference.
Integrate over the full height line at a fixed base point. -/
def shiftEnergy (f : ℝ → ℝ) (b : ℝ) := ∫ s, (f s - f (s+b))^2

/-- Nonnegativity.
The squared difference has nonnegative integral. -/
theorem shiftEnergy_nonneg (f : ℝ → ℝ) (b : ℝ) : 0 ≤ shiftEnergy f b :=
  integral_nonneg fun _ => sq_nonneg _

/-- Symmetry.
Reversing the increment translates the starting height and
reverses the sign of the difference. -/
theorem shiftEnergy_neg (f : ℝ → ℝ) (b : ℝ) :
    shiftEnergy f (-b) = shiftEnergy f b := by
  unfold shiftEnergy
  rw [← integral_add_right_eq_self (fun s => (f s - f (s+b))^2) (-b)]
  simp only [neg_add_cancel_right,sub_sq_comm (f _) (f _)]

/-- Measurable squared difference.
The profile and the increment may depend on the same variables. -/
theorem measurable_shiftEnergy {Z : Type*} [MeasurableSpace Z]
    {F : Z → ℝ → ℝ} {t : Z → ℝ} (hm : Measurable (uncurry F)) (ht : Measurable t) :
    Measurable (fun z => shiftEnergy (F z) (t z)) := by
  have he : Measurable (fun p : Z × ℝ => (F p.1 p.2 - F p.1 (p.2 + t p.1)) ^ 2) :=
    (hm.sub (hm.comp (measurable_fst.prodMk (measurable_snd.add
      (ht.comp measurable_fst))))).pow_const 2
  exact he.stronglyMeasurable.integral_prod_right'.measurable

/-- Uniform bound.
A difference of two translates has norm at most twice
the height norm bound. -/
theorem HeightBound.energy (hf : HeightBound f K) (hm : Measurable f) (b : ℝ) :
    HeightBound (fun s => f s - f (s+b)) (2*K) := by
  simpa only [sub_neg_eq_add] using hf.shift_sub hm (-b)

/-- Intermediate increment.
Insert the translate by v and shift the starting height in
the second integral. -/
theorem shiftEnergy_split (hf : HeightBound f K) (hm : Measurable f) (b v : ℝ) :
    shiftEnergy f b ≤ 2 * (shiftEnergy f v + shiftEnergy f (v-b)) := by
  have hi := (hf.energy hm v).2.1
  have hj := (hf.energy hm (v-b)).2.1.comp_add_right b
  have he := integral_mono (hf.energy hm b).2.1 ((hi.add hj).const_mul 2)
    (fun s => by
      simp only [Pi.add_apply,show s+b+(v-b) = s+v by ring]
      nlinarith [sq_nonneg (f s + f (s+b) - 2*f (s+v))])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hi hj,
    integral_add_right_eq_self (fun s => (f s - f (s+(v-b)))^2) b] at he
  exact he

/-- Comparison with a fixed interval.
Use symmetry to make the given increment nonnegative.
The second integration interval lies inside the symmetric
interval of radius d, so its contribution is at most twice
the integral over positive increments. -/
theorem shiftEnergy_interval (hf : HeightBound f K) (hm : Measurable f)
    (hd : 0 < d) (hb : |b| ≤ d) :
    d * shiftEnergy f b ≤ 6 * ∫ v in Ioc 0 d, shiftEnergy f v := by
  have he : Measurable (shiftEnergy f) :=
    measurable_shiftEnergy (F := fun _ => f) (hm.comp measurable_snd) measurable_id
  have hi (x y : ℝ) : IntervalIntegrable (shiftEnergy f) volume x y := by
    apply (intervalIntegrable_const (c := (2*K)^2)).mono_fun he.aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [Real.norm_of_nonneg (shiftEnergy_nonneg _ _),Real.norm_of_nonneg (sq_nonneg _)]
    exact (hf.energy hm t).2.2
  have ht : IntervalIntegrable (fun v => shiftEnergy f (v-|b|)) volume 0 d := by
    simpa only [sub_add_cancel] using (hi (0-|b|) (d-|b|)).comp_sub_right |b|
  have hs := intervalIntegral.integral_mono_on hd.le intervalIntegrable_const
    (((hi 0 d).add ht).const_mul 2) (fun v _ => shiftEnergy_split hf hm |b| v)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi 0 d) ht,intervalIntegral.integral_comp_sub_right] at hs
  have hu := intervalIntegral.integral_mono_interval (f := shiftEnergy f)
    (show -d ≤ 0-|b| by linarith) (by linarith : 0-|b| ≤ d-|b|)
    (by linarith [abs_nonneg b]) (Eventually.of_forall (shiftEnergy_nonneg f)) (hi (-d) d)
  have hn := intervalIntegral.integral_comp_neg (a := 0) (b := d) (shiftEnergy f)
  simp only [shiftEnergy_neg,neg_zero] at hn
  have hx : shiftEnergy f |b| = shiftEnergy f b := by
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,shiftEnergy_neg]
  rw [hx] at hs
  rw [← intervalIntegral.integral_of_le hd.le]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi (-d) 0) (hi 0 d)]

end
end Flows.Framework
