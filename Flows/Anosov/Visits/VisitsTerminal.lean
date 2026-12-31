module

public import Flows.Anosov.Visits.VisitsTranslate

/-! # Transfer of the improper integral bound to initial labels -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ μ' : Measure M} {ρ K C : ℝ}

/-- Almost everywhere finiteness.
Use a finite integral at a positive exponent. -/
theorem improper_finite (A : Flow M) (hF : Continuous F) (hr : 0 < ρ)
    (h : (∫⁻ x, (improper A F x)^ρ ∂μ) ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, improper A F x < ∞ := by
  have hm : Measurable (fun x => (improper A F x)^ρ) :=
    (improper_measurable A hF).pow_const ρ
  filter_upwards [ae_lt_top hm (h.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
  exact lt_top_iff_ne_top.mpr fun he => hx.ne (by rw [he,ENNReal.top_rpow_of_pos hr])

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- Integral comparison after transport.
Pass from measurable sets to all nonnegative measurable functions. -/
theorem transfer_integral [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hk : 0 < K) {T : M → M} (ht : Measurable T)
    (h : ∀ E, MeasurableSet E → K*μ.real (T ⁻¹' E) ≤ μ'.real E)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal K * (∫⁻ x, f (T x) ∂μ) ≤ ∫⁻ x, f x ∂μ' := by
  have he : ENNReal.ofReal K • μ.map T ≤ μ' := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [smul_apply,smul_eq_mul,Measure.map_apply ht hE]
    have hh := ENNReal.ofReal_le_ofReal (h E hE)
    rwa [ENNReal.ofReal_mul hk.le,ofReal_measureReal,ofReal_measureReal] at hh
  have hg := lintegral_mono' he (le_refl f)
  rwa [lintegral_smul_measure,smul_eq_mul,lintegral_map hf ht] at hg

/-- Terminal estimate.
Apply the upper passage comparison for the initial and terminal measures. -/
theorem terminal [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (A : Flow M) (hF : Continuous F) (hk : 0 < K) {t : ℝ}
    (h : ∀ E, MeasurableSet E → K*μ.real (A.act t ⁻¹' E) ≤ μ'.real E)
    (he : (∫⁻ x, (improper A F x)^ρ ∂μ') ≤ ENNReal.ofReal C) :
    (∫⁻ x, (improper A F (A.act t x))^ρ ∂μ) ≤ ENNReal.ofReal (K⁻¹ * C) := by
  have ht : Measurable (A.act t) := (A.joint.comp (continuous_const.prodMk continuous_id)).measurable
  have hi := transfer_integral hk ht h ((improper_measurable A hF).pow_const ρ)
  have hh := mul_le_mul_right (hi.trans he) (ENNReal.ofReal K⁻¹)
  rwa [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hk.ne',
    ENNReal.ofReal_one,one_mul,← ENNReal.ofReal_mul (by positivity)] at hh


end Flows.Anosov.Visits
