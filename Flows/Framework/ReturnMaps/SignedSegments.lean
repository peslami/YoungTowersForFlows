module

public import Flows.Framework.ReturnMaps.AlignedSums
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Signed integrals along orbit segments

A negative terminal time reverses the orientation of the interval.
The formulas for joining consecutive segments therefore require no
ordering of the three endpoints.
-/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
variable {P M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {g : M → ℝ} {L : ℝ}

namespace BorelFlow

/-- Signed orbit integral. The given point is
the origin of the time coordinate. -/
noncomputable def segment (ψ : BorelFlow M) (g : M → ℝ) (x : M) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, g (ψ.act s x)

/-- Variable interval. Integrate indicators of the
positive and negative time intervals separately. -/
theorem measurable_segment (ψ : BorelFlow M) (hg : Measurable g) :
    Measurable (uncurry (ψ.segment g)) := by
  have hm : Measurable fun q : (M × ℝ) × ℝ => g (ψ.act q.2 q.1.1) :=
    hg.comp (ψ.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have hw (a b : M × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable fun p : M × ℝ => ∫ s in Ioc (a p) (b p), g (ψ.act s p.1) := by
    have hs : MeasurableSet {q : (M × ℝ) × ℝ | q.2 ∈ Ioc (a q.1) (b q.1)} :=
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have hi : Measurable fun p : M × ℝ =>
        ∫ s, (Ioc (a p) (b p)).indicator (fun r => g (ψ.act r p.1)) s :=
      (hm.indicator hs).stronglyMeasurable.integral_prod_right'.measurable
    simpa only [integral_indicator measurableSet_Ioc] using hi
  exact (hw _ _ measurable_const measurable_snd).sub (hw _ _ measurable_snd measurable_const)

/-- Interval integrability. The observable is
bounded on the entire orbit. -/
theorem on_interval (ψ : BorelFlow M) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (x : M) (a b : ℝ) : IntervalIntegrable (fun s => g (ψ.act s x)) volume a b := by
  have hm : Measurable (fun s => g (ψ.act s x)) :=
    hg.comp (ψ.measurable.comp (measurable_id.prodMk measurable_const))
  apply intervalIntegrable_iff.mpr
  unfold uIoc
  exact Integrable.of_bound hm.aestronglyMeasurable L
    (Filter.Eventually.of_forall fun _ => hb _)

/-- Size of a signed integral. The absolute length
controls either orientation. -/
theorem segment_bound (ψ : BorelFlow M) (hb : ∀ p, |g p| ≤ L) (x : M) (t : ℝ) :
    |ψ.segment g x t| ≤ L * |t| := by
  simpa only [segment,Real.norm_eq_abs,sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => g (ψ.act s x)) (C := L) (fun s _ => hb _))

/-- Signed concatenation. The second segment begins
at the point reached at time `t`. -/
theorem segment_add (ψ : BorelFlow M) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (x : M) (t u : ℝ) :
    ψ.segment g x (t+u) = ψ.segment g x t + ψ.segment g (ψ.act t x) u := by
  have he (s : ℝ) : g (ψ.act s (ψ.act t x)) = g (ψ.act (t+s) x) := by
    rw [← ψ.add,add_comm]
  unfold segment
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left (fun s => g (ψ.act s x)) t,add_zero,
    intervalIntegral.integral_add_adjacent_intervals (ψ.on_interval hg hb x _ _)
      (ψ.on_interval hg hb x _ _)]

/-- Integrable signed segments. Integrability of
the terminal time suffices for a bounded observable. -/
theorem integrable_segment [MeasurableSpace P] {ν : Measure P} (ψ : BorelFlow M)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) {b : P → M} (hm : Measurable b)
    {t : P → ℝ} (ht : Integrable t ν) :
    Integrable (fun p => ψ.segment g (b p) (t p)) ν := by
  apply (ht.abs.const_mul L).mono' ((ψ.measurable_segment hg).comp_aemeasurable
    (hm.aemeasurable.prodMk ht.aemeasurable)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun _ => ψ.segment_bound hb _ _

end BorelFlow
end Flows.Framework
