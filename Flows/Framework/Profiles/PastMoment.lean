module

public import Flows.Framework.Profiles.PastClocks

/-! # Transfer of the exponential moment to the past -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)

/-- Stable moment at the preceding return.
The inverse return preserves the joint measure. -/
theorem preceding_integrable {a : ℝ}
    (h : Integrable (fun x => Real.exp (a * T.B.timeS x)) T.ν) :
    Integrable (fun p => Real.exp (a * T.B.timeS (backward T.B p).1)) V.E.m := by
  have hf : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  exact (hf.comp V.E.inverse_preserves).integrable_comp_of_integrable h

/-- Unstable moment at the preceding return.
The bounded endpoint shifts preserve the same positive exponent. -/
theorem previous_integrable {a : ℝ} (ha : 0 < a)
    (h : Integrable (fun x => Real.exp (a * T.B.timeS x)) T.ν) :
    Integrable (fun y => Real.exp (a * V.previousTime y)) V.E.m.snd := by
  obtain ⟨K,hK⟩ := T.bounded
  have hm : Measurable (fun y => Real.exp (a * V.previousTime y)) :=
    (measurable_const.mul V.measurable_previousTime).exp
  apply (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).2
  refine ((V.preceding_integrable h).const_mul (Real.exp (a * (2*K)))).mono'
    (hm.comp measurable_snd).aestronglyMeasurable ?_
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  filter_upwards [hs.quasiMeasurePreserving.ae V.full] with p hp
  change ‖Real.exp (a * V.previousTime p.2)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp,
    ← mul_add]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have e := V.preceding_eq 1 p hp
  simp only [preceding, elapsed, add_zero, iterate_one] at e
  linarith [(abs_le.mp (hK p.1 (V.π p.2))).1,
    (abs_le.mp (hK (backward T.B p).1 (V.π (backward T.B p).2))).2]

end Realization
end YoungStructure
end Flows.Framework
