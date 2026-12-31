module

public import Flows.Anosov.Visits.VisitsThreshold

/-! # A quantitative estimate on a sublevel set -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] {σ : Measure M} {D C ρ : ℝ}

omit [MetricSpace M] [ChartedSpace Space M] in
/-- Half of the normalized measure.
Compare the fractional integral on the complement with the given upper bound. -/
theorem half_below {f : M → ℝ≥0∞} {S : Set M}
    (hσ : σ univ = 1) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hi : (∫⁻ p, (f p)^ρ ∂σ) ≤ ENNReal.ofReal C) (hm : MeasurableSet S)
    (hs : ∀ᵐ p ∂σ, f p ≤ ENNReal.ofReal ((2*C+1)^ρ⁻¹) → p ∈ S) :
    ENNReal.ofReal (1/2) ≤ σ S := by
  have : IsFiniteMeasure σ := ⟨by rw [hσ]; exact ENNReal.one_lt_top⟩
  have hl : ENNReal.ofReal (2*C+1) * σ Sᶜ ≤ ENNReal.ofReal C := by
    rw [← setLIntegral_const]
    refine le_trans ?_ ((setLIntegral_le_lintegral Sᶜ _).trans hi)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem hm.compl] with p hp hp'
    have hh := ENNReal.rpow_le_rpow (le_of_not_ge (mt hp hp')) hρ.le
    rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) hρ.le,
      Real.rpow_inv_rpow (by positivity) hρ.ne'] at hh
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hC, ← Measure.real, measureReal_compl hm,
    show σ.real univ = 1 by simp [Measure.real, hσ]] at hr
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  change 1/2 ≤ σ.real S
  by_contra! h
  nlinarith [mul_pos (show 0 < 2*C+1 by positivity) (sub_pos.mpr h)]

end Flows.Anosov.Visits
