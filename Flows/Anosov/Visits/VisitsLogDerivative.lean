module

public import Flows.Anosov.Visits.VisitsFiniteShift

/-! # Logarithmic evolution of the improper integral -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {x : M} {t : ℝ}

/-- Strict positivity.
Use the lower bound at every point of the orbit. -/
theorem finite_pos (hF : Continuous F) (hf : ∀ p, |F p| ≤ B) (hb : 0 ≤ B)
    (hx : improper A F x ≠ ∞) (t : ℝ) :
    0 < (improper A F (A.act t x)).toReal :=
  (exp_pos _).trans_le
    ((ENNReal.ofReal_le_iff_le_toReal ((finite_shift A hF hf t x).mpr hx)).mp
      (improper_lower A hF hf hb _))

/-- Derivative along a forward orbit.
Differentiate the translation identity on the half line. -/
theorem finite_derivative (hF : Continuous F) (hf : ∀ p, |F p| ≤ B)
    (hx : improper A F x ≠ ∞) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (improper A F (A.act s x)).toReal)
      (-F (A.act t x) * (improper A F (A.act t x)).toReal - 1) (Ici 0) t := by
  have hc : Continuous (fun u => exp (total A F u x)) :=
    (continuous_iff_continuousAt.mpr fun u => (total_derivative A hF x u).continuousAt).rexp
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hh := ((total_derivative A hF x t).neg.exp).mul (hd.const_sub (improper A F x).toReal)
  rw [finite_identity hF hf hx ht]
  convert hh.hasDerivWithinAt.congr_of_mem
    (f₁ := fun s => (improper A F (A.act s x)).toReal)
    (fun _ hs => finite_identity hF hf hx hs) (mem_Ici.mpr ht) using 1
  have he := exp_neg (total A F t x)
  simp only [Pi.neg_apply,he]
  field_simp
  ring

/-- Logarithmic derivative.
Divide by the strictly positive integral to obtain the reciprocal term. -/
theorem finite_log_derivative (hF : Continuous F) (hf : ∀ p, |F p| ≤ B) (hb : 0 ≤ B)
    (hx : improper A F x ≠ ∞) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => log (improper A F (A.act s x)).toReal)
      (-F (A.act t x) - reciprocal A F (A.act t x)) (Ici 0) t := by
  have hp := finite_pos hF hf hb hx t
  have hd := (finite_derivative hF hf hx ht).log hp.ne'
  rw [sub_div,mul_div_cancel_right₀ _ hp.ne',one_div] at hd
  exact hd

/-- Continuity of the reciprocal.
Use finiteness at the initial point and every translated point. -/
theorem finite_reciprocal (hF : Continuous F) (hf : ∀ p, |F p| ≤ B) (hb : 0 ≤ B)
    (hx : improper A F x ≠ ∞) :
    ContinuousOn (fun s => reciprocal A F (A.act s x)) (Ici 0) :=
  fun t ht => (finite_derivative hF hf hx ht).continuousWithinAt.inv₀
    (finite_pos hF hf hb hx t).ne'


end Flows.Anosov.Visits
