module

public import Flows.Framework.ReturnMaps.MapClocks
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrability of the adjusted stable clock

The estimates use the same future measure on both sides. They
can be applied after normalization of a reference measure.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
variable [Countable ι] [MeasurableSingletonClass ι] (H : Alignment D.rectangle)
    {c L : ℝ}
variable {μ : Measure X} [IsFiniteMeasure μ]
include H

/-- Stable clock integrability. The bounded
correction at the origins is integrable on a finite measure space. -/
theorem integrable_stable (ht : ∀ p, |P.τ p| ≤ L)
    (hi : Integrable (fun x => (D.length (D.label x) : ℝ)) μ) :
    Integrable H.timeS μ := by
  apply ((hi.mul_const L).add (integrable_const (2*H.K))).mono'
    H.clocks.1.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact stable_upper H ht x

omit [IsFiniteMeasure μ] in
/-- Exponential tail. Divide the exponent for the
section length by the roof upper bound. The two endpoint corrections
give a constant factor outside the integral. -/
theorem exponential_stable (hL : 0 < L) (ht : ∀ p, |P.τ p| ≤ L)
    (hc : 0 < c) (hi : Integrable (fun x => Real.exp (c * D.length (D.label x))) μ) :
    Integrable (fun x => Real.exp (c / L * H.timeS x)) μ := by
  apply (hi.mul_const (Real.exp (c/L * (2*H.K)))).mono'
    (measurable_const.mul H.clocks.1).exp.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (stable_upper H ht x))
    (div_pos hc hL).le).trans_eq ?_
  field_simp

end MapSection
end Flows.Framework
