module

public import Flows.Framework.Towers.YoungStructure
public import Flows.Framework.Towers.CountAgreement
public import ErgodicTheory.Suspension.LongerReturns

/-! # Integrals and exponential tails under grouping

Invariance suffices for the integral identity even when the times
are signed. For the exponential integral, bound the average by the
largest of the individual times along each finite orbit segment.
-/

@[expose] public section
open MeasureTheory Filter
namespace Flows.Framework
namespace Tower
variable {P : Type*} [MeasurableSpace P] {R : P → P} {r : P → ℝ} {m : Measure P}

/-- Integrability of sums. Each summand is integrable
by invariance. -/
theorem elapsed_integrable (hR : MeasurePreserving R m m) (hr : Integrable r m) (k : ℕ) :
    Integrable (elapsed R r k) m := by
  induction k with
  | zero => exact integrable_zero _ _ _
  | succ k ih => exact hr.add (hR.integrable_comp_of_integrable ih)

/-- Integral of a sum. All terms have the same integral
with respect to the invariant measure. -/
theorem integral_elapsed (hR : MeasurePreserving R m m) (hr : Integrable r m) (k : ℕ) :
    (∫ x, elapsed R r k x ∂m) = k * ∫ x, r x ∂m := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih =>
    have hi := elapsed_integrable hR hr k
    have he := integral_map hR.measurable.aemeasurable (f := elapsed R r k)
      (by rw [hR.map_eq]; exact hi.aestronglyMeasurable)
    rw [hR.map_eq] at he
    simp only [elapsed]
    have hj : Integrable (fun x => elapsed R r k (R x)) m := hR.integrable_comp_of_integrable hi
    rw [integral_add hr hj,← he,ih,Nat.cast_succ]
    ring

omit [MeasurableSpace P] in
/-- Exponential majorant. The sum of exponentials
dominates the exponential of the average along the orbit. -/
theorem exp_elapsed (R : P → P) (r : P → ℝ) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 0 < k) (x : P) :
    Real.exp (c / k * elapsed R r k x) ≤
      elapsed R (fun y => Real.exp (c * r y)) k x := by
  rw [elapsed_eq,elapsed_eq]
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range k)
    (fun i => r (R^[i] x)) (Finset.nonempty_range_iff.mpr hk.ne')
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => Real.exp (c * r (R^[i] x)))
    (fun i _ => (Real.exp_pos _).le) hj)
  apply Real.exp_le_exp.mpr
  have h := Finset.sum_le_sum hmax
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left h (div_pos hc hk').le).trans_eq ?_
  field_simp

/-- Exponential integrability. A block of length
`k` admits the original exponent divided by `k`. -/
theorem elapsed_exponential (hR : MeasurePreserving R m m) (hr : Measurable r)
    {c : ℝ} (hc : 0 < c) (hi : Integrable (fun x => Real.exp (c * r x)) m)
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun x => Real.exp (c / k * elapsed R r k x)) m := by
  apply (elapsed_integrable hR hi k).mono'
    (measurable_const.mul (measurable_elapsed hR.measurable hr k)).exp.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact exp_elapsed R r hc hk x

end Tower

/-- Remark 2.4 (Exponential tail for the grouped stable clock).
The future measure stays fixed. -/
theorem YoungStructure.grouped_tail {X Y ι M : Type*} [MeasurableSpace M] [MetricSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    (h : T.ExponentialTail) {k : ℕ} (hk : 0 < k) :
    ∃ d : ℝ, 0 < d ∧ Integrable (fun x => Real.exp (d * Tower.elapsed T.F T.B.timeS k x)) T.ν := by
  obtain ⟨c,hc,hi⟩ := h
  exact ⟨c / k, div_pos hc (by exact_mod_cast hk),
    Tower.elapsed_exponential T.strips.invariant T.timeS hc hi hk⟩

end Flows.Framework
