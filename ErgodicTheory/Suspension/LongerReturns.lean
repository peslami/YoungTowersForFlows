module

public import ErgodicTheory.Suspension.Invariance

/-! # Projected measure for longer returns

Integrating over consecutive returns multiplies the total time spent
in each measurable set by the number of returns. Taking the entire phase
space gives the same factor for the mass before normalization.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Flows.Framework.Tower

variable {P M : Type*}

/-- Time of consecutive returns. The first term
starts at the current point of the section. -/
def elapsed (R : P → P) (r : P → ℝ) : ℕ → P → ℝ
  | 0, _ => 0
  | n+1, p => r p + elapsed R r n (R p)

/-- Return sum. This is the sum along the first
iterates, starting at the zeroth iterate. -/
theorem elapsed_eq (R : P → P) (r : P → ℝ) (n : ℕ) (p : P) :
    elapsed R r n p = ∑ j ∈ Finset.range n, r (R^[j] p) := by
  induction n generalizing p with
  | zero => simp [elapsed]
  | succ n ih => rw [elapsed, ih, Finset.sum_range_succ', add_comm]; rfl

variable [MeasurableSpace P] {R : P → P} {r : P → ℝ} {m : Measure P}

/-- Measurability of elapsed time. Each sum involves
only finitely many returns. -/
theorem measurable_elapsed (hR : Measurable R) (hr : Measurable r) (n : ℕ) :
    Measurable (elapsed R r n) := by
  induction n with
  | zero => exact measurable_const (a := (0 : ℝ))
  | succ n ih => exact hr.add (ih.comp hR)

/-- Nonnegative elapsed time. The exceptional set
can be pulled back through every return. -/
theorem elapsed_nonneg (hR : MeasurePreserving R m m) (h0 : ∀ᵐ p ∂m, 0 ≤ r p) (n : ℕ) :
    ∀ᵐ p ∂m, 0 ≤ elapsed R r n p := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ n ih =>
    filter_upwards [h0, hR.quasiMeasurePreserving.ae ih] with p hp ht
    exact add_nonneg hp ht

variable [MeasurableSpace M] {o : P → ℝ → M}

/-- Time spent over several returns. Integrating the
second segment after one return preserves its integral. -/
theorem duration_iterate (hR : MeasurePreserving R m m) (hr : Measurable r)
    (h0 : ∀ᵐ p ∂m, 0 ≤ r p) (ho : Measurable (Function.uncurry o))
    (hb : ∀ᵐ p ∂m, ∀ s, o p (r p + s) = o (R p) s) {S : Set M} (hs : MeasurableSet S)
    (n : ℕ) :
    (∫⁻ p, duration o S (elapsed R r n) p ∂m) = n * ∫⁻ p, duration o S r p ∂m := by
  induction n with
  | zero => simp [duration, elapsed]
  | succ n ih =>
    have hm := measurable_duration ho hs (measurable_elapsed hR.measurable hr n)
    rw [Nat.cast_succ, add_mul, one_mul, ← ih, add_comm (∫⁻ p, duration o S (elapsed R r n) p ∂m),
      ← hR.lintegral_comp hm,
      ← lintegral_add_left (measurable_duration ho hs hr)]
    apply lintegral_congr_ae
    filter_upwards [h0, hb, hR.quasiMeasurePreserving.ae (elapsed_nonneg hR h0 n)]
      with p hp he hn
    have hw := concatenate (fun s => S.indicator (fun _ => (1 : ℝ≥0∞)) (o p s)) hp hn
    simp_rw [he] at hw
    exact hw.symm

omit [MeasurableSpace P] [MeasurableSpace M] in
/-- Total duration. Every instant under the roof is
counted for the entire phase space. -/
theorem total_duration (o : P → ℝ → M) (r : P → ℝ) (p : P) :
    duration o univ r p = ENNReal.ofReal (r p) := by
  simp [duration, Real.volume_Ico]

/-- Same projected measure. The change in mean
return time cancels the change in total duration. -/
theorem projected_iterate (hR : MeasurePreserving R m m) (hr : Measurable r)
    (h0 : ∀ᵐ p ∂m, 0 ≤ r p) (ho : Measurable (Function.uncurry o))
    (hb : ∀ᵐ p ∂m, ∀ s, o p (r p + s) = o (R p) s) {n : ℕ} (hn : 0 < n) :
    (lift m (elapsed R r n)).map (Function.uncurry o) =
      (lift m r).map (Function.uncurry o) := by
  have hw := duration_iterate hR hr h0 ho hb MeasurableSet.univ n
  simp_rw [total_duration] at hw
  have hne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine Measure.ext fun S hs => ?_
  rw [projected m (measurable_elapsed hR.measurable hr n) ho hs, projected m hr ho hs,
    duration_iterate hR hr h0 ho hb hs n, hw,
    ENNReal.mul_inv (.inl hne) (.inl (ENNReal.natCast_ne_top n)), mul_comm (n : ℝ≥0∞)⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel_left hne (ENNReal.natCast_ne_top n)]

end Flows.Framework.Tower
