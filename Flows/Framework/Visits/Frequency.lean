module

public import Flows.Framework.Visits.VisitRuns

/-! # From the weight inequalities to exponentially frequent visits

One fixed small parameter suffices. A deficit in visits forces a large
initial weight, whose integral controls the measure of the deficit set.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}

/-- Initial weight on a deficit set. Choose the visit
fraction so the growth term consumes at most half the decay exponent. -/
theorem Along.large {x : X} (h : Along F Z w C c ε x) (hC : 0 < C) (hc : 0 < c)
    (he : 0 < ε) (hw : ∀ x, 1 ≤ w x) {n : ℕ}
    (hn : count F Z n x < c / (2 * (2*C+c)) * n) :
    Real.exp (ε * (c/2*n-C)) ≤ w x := by
  have hpos : 0 < 2*C+c := by positivity
  have hb : (2*C+c) * count F Z n x ≤ c/2*n := by
    refine (mul_le_mul_of_nonneg_left hn.le hpos.le).trans_eq ?_
    field_simp
  have hg := (hw _).trans (h.growth hC he (zero_le_one.trans (hw x)) n)
  have ht : 1 ≤ Real.exp (-(ε * (c/2*n-C))) * w x := by
    refine hg.trans (mul_le_mul_of_nonneg_right (Real.exp_monotone ?_)
      (zero_le_one.trans (hw x)))
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  rw [Real.exp_neg,inv_mul_eq_div] at ht
  simpa using (le_div_iff₀ (Real.exp_pos _)).mp ht

variable [MeasurableSpace X] {ν : Measure X}

/-- One full-measure set. Pull every length estimate
back to every starting iterate using invariance. -/
theorem Bounds.along (h : Bounds F Z ν C c ε w) (hf : MeasurePreserving F ν ν) :
    ∀ᵐ x ∂ν, Along F Z w C c ε x := by
  have he := ae_all_iff.mpr fun k : ℕ => (hf.iterate k).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun n : ℕ => h (n+1) (Nat.succ_pos _))
  filter_upwards [he] with x hx
  constructor
  · intro k
    simpa using (hx k 0).1
  · intro k l hl
    cases l with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hl)
    | succ n => exact (hx k n).2

/-- Exponential frequency from weights. Integrate
the initial weight to bound the measure of the exceptional set. -/
theorem Weights.often (h : Weights F Z ν) (hf : MeasurePreserving F ν ν) :
    Often F Z ν := by
  obtain ⟨C,c,δ,hC,hc,hd,h⟩ := h
  obtain ⟨w,hm,hw,hi,hb⟩ := h δ hd le_rfl
  refine ⟨c/(2*(2*C+c)),δ*c/2,C*Real.exp (δ*C),by positivity,by positivity,
    by positivity,fun n _ => ?_⟩
  let L := Real.exp (δ*(c/2*n-C))
  have hL : 0 < L := Real.exp_pos _
  have hsub : {x | count F Z n x < c/(2*(2*C+c)) * n} ≤ᵐ[ν]
      {x | ENNReal.ofReal L ≤ ENNReal.ofReal (w x)} := by
    filter_upwards [hb.along hf] with x hx
    exact fun hn => ENNReal.ofReal_le_ofReal (hx.large hC hc hd hw hn)
  refine (measure_mono_ae hsub).trans ((meas_ge_le_lintegral_div hm.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).trans
    ((ENNReal.div_le_div_right hi _).trans_eq ?_))
  rw [← ENNReal.ofReal_div_of_pos hL,div_eq_mul_inv,← Real.exp_neg, mul_assoc,
    ← Real.exp_add]
  congr 3
  ring

end Flows.Framework.Visits
