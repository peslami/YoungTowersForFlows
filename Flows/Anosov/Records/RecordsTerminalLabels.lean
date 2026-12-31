module

public import Flows.Anosov.Records.RecordsDistortion
public import Flows.Anosov.Visits.VisitsExpandedLabels

/-! # Integrals on terminal labels -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Transverse Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {γ : ℝ → M}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ξ : Measure M} [IsFiniteMeasure ξ]
    {Q : Set ℝ} {k t C : ℝ}

/-- Terminal comparison.
Transfer the integral to the normalized initial restriction. -/
theorem terminal_labels (hp : ν Q ≠ 0) (hγ : AEMeasurable γ (ν.restrict Q))
    (hk : 0 < k)
    (hT : ∀ E, MeasurableSet E → k*(arcMeasure ν Q γ).real (A.act t ⁻¹' E) ≤ ξ.real E)
    {g : M → ℝ≥0∞} (hg : Measurable g) (hi : (∫⁻ p, g p ∂ξ) ≤ ENNReal.ofReal C) :
    (∫⁻ x, g (A.act t (γ x)) ∂((ν Q)⁻¹ • ν.restrict Q)) ≤ ENNReal.ofReal (k⁻¹*C) := by
  have : IsFiniteMeasure (arcMeasure ν Q γ) :=
    ⟨(normalized_mass hp hγ).trans_lt ENNReal.one_lt_top⟩
  have ht : Measurable (A.act t) := (A.joint.comp (continuous_const.prodMk continuous_id)).measurable
  have hgm : Measurable (fun p => g (A.act t p)) := hg.comp ht
  have hu := transfer_integral hk ht hT hg
  have hh := mul_le_mul_right (hu.trans hi) (ENNReal.ofReal k⁻¹)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hk.ne',
    ENNReal.ofReal_one,one_mul,← ENNReal.ofReal_mul (by positivity),arcMeasure,
    lintegral_smul_measure,lintegral_map' hgm.aemeasurable hγ] at hh
  rw [lintegral_smul_measure]
  exact hh

/-- Real integral.
Deduce integrability and retain the numerical bound. -/
theorem terminal_real (hp : ν Q ≠ 0) (hγ : AEMeasurable γ (ν.restrict Q))
    (hk : 0 < k) (hC : 0 ≤ C)
    (hT : ∀ E, MeasurableSet E → k*(arcMeasure ν Q γ).real (A.act t ⁻¹' E) ≤ ξ.real E)
    {g : M → ℝ} (hg : Measurable g) (hn : ∀ p, 0 ≤ g p)
    (hi : (∫⁻ p, ENNReal.ofReal (g p) ∂ξ) ≤ ENNReal.ofReal C) :
    Integrable (fun x => g (A.act t (γ x))) ((ν Q)⁻¹ • ν.restrict Q) ∧
    (∫ x, g (A.act t (γ x)) ∂((ν Q)⁻¹ • ν.restrict Q)) ≤ k⁻¹*C := by
  have hb := terminal_labels hp hγ hk hT hg.ennreal_ofReal hi
  have ht : Measurable (A.act t) := (A.joint.comp (continuous_const.prodMk continuous_id)).measurable
  have hm : AEStronglyMeasurable (fun x => g (A.act t (γ x))) ((ν Q)⁻¹ • ν.restrict Q) :=
    ((hg.comp ht).comp_aemeasurable (hγ.smul_measure _)).aestronglyMeasurable
  have he : 0 ≤ᵐ[(ν Q)⁻¹ • ν.restrict Q] fun x => g (A.act t (γ x)) := ae_of_all _ fun _ => hn _
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal he).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae he hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Flows.Anosov.Records
