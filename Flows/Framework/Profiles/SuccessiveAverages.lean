module

public import Flows.Framework.Profiles.IntervalOverlap
public import Flows.Framework.Profiles.TentConvolution

/-! # Two interval averages give triangular smoothing -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Integrability of the moving interval.
All heights in the two integrals belong to one compact interval. -/
theorem moving_integrable (hf : LocallyIntegrable f volume) (r s : ℝ) :
    Integrable (movingInterval r f) ((volume.restrict (Icc (s-r) s)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Icc (s-r) s)
  let I := Icc (s-r) (s+r)
  have hi : Integrable (I.indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hf.integrableOn_isCompact isCompact_Icc)
  have hj := (integrable_const (μ := μ) (1:ℝ)).mul_prod hi
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc p.1 (p.1+r)} :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  apply (hj.indicator hm).congr
  have hu : ∀ᵐ v ∂μ, v ∈ Icc (s-r) s := ae_restrict_mem measurableSet_Icc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with p hp
  change p.1 ∈ Icc (s-r) s at hp
  by_cases h : p.2 ∈ Icc p.1 (p.1+r)
  · have ht : p.2 ∈ I := ⟨hp.1.trans h.1,h.2.trans (by linarith [hp.2])⟩
    rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Icc p.1 (p.1+r)} from h)]
    simp only [one_mul,indicator_of_mem ht,movingInterval,indicator_of_mem h]
  rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ Icc p.1 (p.1+r)} from h)]
  exact (indicator_of_notMem h f).symm

/-- Successive interval averages.
First average forward from the varying left endpoint and then
average these values backward from the evaluation height. -/
theorem successive_averages (hf : LocallyIntegrable f volume) (hr : 0 < r) (s : ℝ) :
    (∫ v in Icc (s-r) s, (∫ t in Icc v (v+r), f t) / r) / r = tentAverage r f s := by
  have he (v : ℝ) : (∫ t in Icc v (v+r), f t) = ∫ t, movingInterval r f (v,t) :=
    (integral_indicator (f := f) measurableSet_Icc).symm
  simp_rw [he]
  rw [integral_div,← integral_prod _ (moving_integrable hf r s),
    integral_prod_symm _ (moving_integrable hf r s)]
  simp_rw [moving_overlap]
  rw [← integral_div,← integral_div,tentAverage]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [tent]
  field_simp

end
end Flows.Framework
