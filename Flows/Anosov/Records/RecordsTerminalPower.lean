module

public import Flows.Anosov.Records.RecordsThroughCell
public import Flows.Anosov.Records.RecordsTerminalLabels

/-! # Power integral on the terminal arc -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {γ : ℝ → M}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ξ : Measure M} [IsFiniteMeasure ξ]
    {Q : Set ℝ} {k t C ρ : ℝ} {F : M → ℝ}

/-- Terminal power.
Use domination of the transported arc measure. -/
theorem terminal_power (hp : ν Q ≠ 0) (hγ : AEMeasurable γ (ν.restrict Q))
    (hk : 0 < k) (hC : 0 ≤ C) (hr : 0 < ρ)
    (hT : ∀ E, MeasurableSet E → k*(arcMeasure ν Q γ).real (A.act t ⁻¹' E) ≤ ξ.real E)
    (hf : Continuous F) (hi : (∫⁻ p, (improper A F p)^ρ ∂ξ) ≤ ENNReal.ofReal C) :
    let μ := (ν Q)⁻¹ • ν.restrict Q
    let g := fun x => improper A F (A.act t (γ x))
    (∀ᵐ x ∂μ, g x ≠ ∞) ∧ Integrable (fun x => (g x).toReal^ρ) μ ∧
    (∫ x, (g x).toReal^ρ ∂μ) ≤ k⁻¹*C := by
  intro μ g
  have hm := improper_measurable A hf
  have ht : Measurable (A.act t) := (A.joint.comp (continuous_const.prodMk continuous_id)).measurable
  have hg : AEMeasurable (fun x => (g x)^ρ) μ :=
    ((hm.pow_const ρ).comp ht).comp_aemeasurable (hγ.smul_measure _)
  have hu := terminal_labels hp hγ hk hT (hm.pow_const ρ) hi
  constructor
  · filter_upwards [ae_lt_top' hg (hu.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
    intro he
    exact hx.ne (by rw [he,ENNReal.top_rpow_of_pos hr])
  refine terminal_real hp hγ hk hC hT (hm.ennreal_toReal.pow_const ρ)
    (fun p => rpow_nonneg ENNReal.toReal_nonneg _) (le_trans (lintegral_mono ?_) hi)
  intro p
  dsimp only
  rw [ENNReal.toReal_rpow]
  exact ENNReal.ofReal_toReal_le

end Flows.Anosov.Records
