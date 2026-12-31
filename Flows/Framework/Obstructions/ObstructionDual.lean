module

public import Flows.Framework.Obstructions.ObstructionZeros
public import Flows.Framework.Obstructions.ObstructionContinuationPhase

/-! # Duality on the future coordinate -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (x₀ : X) (y₀ : Y)

/-- Complex branch integral.
Pull back the restricted measure on each departure strip. -/
theorem branch_integral (i : ι) {f : X → ℂ} (hf : Measurable f) :
    (∫ y in T.A i, f y ∂T.ν) = ∫ x, (T.q i x : ℂ)*f (T.B.inverse i x) ∂T.ν := by
  have he : T.ν.restrict (T.A i) =
      (T.ν.withDensity fun x => ENNReal.ofReal (T.q i x)).map (T.B.inverse i) := by
    ext A ha
    rw [Measure.map_apply (T.strips.inverse i) ha,
      withDensity_apply _ ((T.strips.inverse i) ha),← lintegral_indicator_one ha,
      T.strips.change i (A.indicator 1) (measurable_const.indicator ha),
      ← lintegral_indicator ((T.strips.inverse i) ha)]
    apply lintegral_congr
    intro x
    by_cases hx : T.B.inverse i x ∈ A <;> simp [indicator,hx]
  rw [he,integral_map (T.strips.inverse i).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (T.strips.measurable i).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (T.strips.positive i x).le,Complex.real_smul]

/-- Complex transfer of an integrable function.
Absolute integrability follows from the nonnegative
identity applied to the norm. -/
theorem dual {f : X → ℂ} (hf : Measurable f) (hi : Integrable f T.ν) :
    (∫ x, f x ∂T.ν) = ∫ x, applyZero T f x ∂T.ν := by
  let _ := T.countable
  have hc : (⋃ i, T.A i) =ᵐ[T.ν] (univ : Set X) :=
    T.strips.cover.mono fun _ hx => ⟨fun _ => trivial,fun _ => hx⟩
  have hm (i : ι) : Measurable fun x => (T.q i x : ℂ)*f (T.B.inverse i x) :=
    (Complex.continuous_ofReal.measurable.comp (T.strips.measurable i)).mul (hf.comp (T.strips.inverse i))
  have he : ∑' i, ∫⁻ x, ‖(T.q i x : ℂ)*f (T.B.inverse i x)‖ₑ ∂T.ν ≠ ⊤ := by
    rw [← lintegral_tsum (fun i => (hm i).eNorm.aemeasurable)]
    have hn := T.strips.sum_integral (fun x => ‖f x‖ₑ) hf.eNorm
    refine ne_top_of_le_ne_top hi.hasFiniteIntegral.ne ?_
    rw [← hn]
    apply le_of_eq
    apply lintegral_congr
    intro x
    apply tsum_congr
    intro i
    rw [eNorm_mul,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (T.strips.positive i x)]
  unfold applyZero
  rw [integral_tsum (fun i => (hm i).aestronglyMeasurable) he]
  simp_rw [← branch_integral T _ hf]
  rw [← integral_iUnion_ae (fun i => (T.strips.sets i).nullMeasurableSet)
    T.strips.disjoint hi.integrableOn,Measure.restrict_congr_set hc,Measure.restrict_univ]

end
end Flows.Framework.YoungStructure.Obstruction
