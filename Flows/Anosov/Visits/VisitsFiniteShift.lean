module

public import Flows.Anosov.Visits.VisitsArcWeight

/-! # Translation of a finite improper integral -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {x : M} {t : ℝ}

/-- Invariance of finiteness.
Shift by an arbitrary real time. -/
theorem finite_shift (A : Flow M) (hF : Continuous F) (hb : ∀ x, |F x| ≤ B)
    (t : ℝ) (x : M) :
    improper A F (A.act t x) ≠ ∞ ↔ improper A F x ≠ ∞ := by
  have h (s : ℝ) := shift_bound A hF hb t s x
  constructor
  · intro hx
    have he : improper A F x ≤ ENNReal.ofReal (exp (B*|t|+B*|t|)) * improper A F (A.act t x) :=
      improper_le (fun s _ => by linarith [(abs_le.mp (h s)).1])
    exact (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hx))).ne
  intro hx
  have he := improper_le (A := A) (F := F) (x := x) (y := A.act t x)
    (fun s _ => (abs_le.mp (h s)).2)
  exact (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hx))).ne

/-- Derivative of the orbit integral.
Differentiate at the terminal time. -/
theorem total_derivative (A : Flow M) (hF : Continuous F) (x : M) (t : ℝ) :
    HasDerivAt (fun s => total A F s x) (F (A.act t x)) t := by
  have hc := Passage.along_continuous A hF x
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Finite segment integral.
Pass from the extended integral to a real integral on a bounded interval. -/
theorem segment_integral (A : Flow M) (hF : Continuous F) (ht : 0 ≤ t) (x : M) :
    (∫⁻ u in Ico (0:ℝ) t, ENNReal.ofReal (exp (total A F u x))) =
      ENNReal.ofReal (∫ u in (0:ℝ)..t, exp (total A F u x)) := by
  have hc : Continuous (fun u => exp (total A F u x)) :=
    (continuous_iff_continuousAt.mpr fun u => (total_derivative A hF x u).continuousAt).rexp
  rw [intervalIntegral.integral_of_le ht,← integral_Ico_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self)
    (ae_of_all _ fun _ => (exp_pos _).le)).symm

/-- Translation identity.
Solve for the integral at the translated initial point. -/
theorem finite_identity (hF : Continuous F) (hf : ∀ x, |F x| ≤ B)
    (hx : improper A F x ≠ ∞) (ht : 0 ≤ t) :
    (improper A F (A.act t x)).toReal = exp (-(total A F t x)) *
      ((improper A F x).toReal - ∫ u in (0:ℝ)..t, exp (total A F u x)) := by
  have hs := improper_split A hF ht x
  rw [segment_integral A hF ht x] at hs
  have h := congrArg ENNReal.toReal hs
  have hp : 0 ≤ ∫ u in (0:ℝ)..t, exp (total A F u x) :=
    intervalIntegral.integral_nonneg_of_forall ht (fun _ => (exp_pos _).le)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((finite_shift A hF hf t x).mpr hx)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (exp_pos _).le] at h
  rw [h,add_sub_cancel_left,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]


end Flows.Anosov.Visits
