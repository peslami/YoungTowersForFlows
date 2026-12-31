module

public import ErgodicTheory.Spectral.TimeTranslation
public import ErgodicTheory.Suspension.Invariance

/-! # Restriction of a flow observable to a bounded time interval -/

@[expose] public section
open MeasureTheory Filter Topology Set
namespace Flows.Framework.BorelFlow

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} [SFinite μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ψ : BorelFlow M) (h : ∀ t, MeasurePreserving (ψ.act t) μ μ)
  (f : Lp E 2 μ) (a : ℝ)

/-- Time restriction. Keep one extra unit
at each end of the interval of observation. -/
noncomputable def cutoff (p : M × ℝ) : E :=
  (Icc (a-1) (a+2)).indicator (fun t => f (ψ.act t p.1)) p.2

omit [InnerProductSpace ℝ E] [SFinite μ] in
/-- Joint measurability. Apply the time restriction
after evaluating the orbit. -/
theorem cutoff_measurable : StronglyMeasurable (ψ.cutoff f a) := by
  have hm := (Lp.stronglyMeasurable f).comp_measurable (ψ.measurable.comp measurable_swap)
  exact hm.indicator (measurableSet_Icc.preimage measurable_snd)

include h in
/-- Square integrability on the product.
Invariance makes the integral in the phase variable constant
throughout the time interval. -/
theorem cutoff_mem : MemLp (ψ.cutoff f a) 2 (μ.prod volume) := by
  have hm := ψ.cutoff_measurable f a
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have ms : StronglyMeasurable (fun p => ‖ψ.cutoff f a p‖ ^ 2) := hm.norm.pow 2
  rw [integrable_prod_iff' ms.aestronglyMeasurable]
  constructor
  · refine .of_forall fun t => ?_
    by_cases ht : t ∈ Icc (a-1) (a+2)
    · simp only [cutoff, indicator_of_mem ht]
      exact (h t).integrable_comp_of_integrable
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    simp [cutoff, ht]
  · have he (t : ℝ) : (∫ x, ‖‖ψ.cutoff f a (x,t)‖ ^ 2‖ ∂μ) =
        (Icc (a-1) (a+2)).indicator (fun _ => ‖f‖ ^ 2) t := by
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases ht : t ∈ Icc (a-1) (a+2)
      · simp only [cutoff, indicator_of_mem ht]
        rw [← integral_sq f]
        exact (integral_map (h t).measurable.aemeasurable
          ((Lp.stronglyMeasurable f).norm.pow 2).aestronglyMeasurable).symm.trans
          (by rw [(h t).map_eq]; rfl)
      simp [cutoff, ht]
    simp_rw [he]
    exact (integrableOn_const (measure_Icc_lt_top (μ := volume)).ne).integrable_indicator
      measurableSet_Icc

end Flows.Framework.BorelFlow
