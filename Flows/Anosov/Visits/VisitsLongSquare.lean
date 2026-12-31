module

public import Flows.Anosov.Visits.VisitsFullReference

/-! # Intervals with a uniform lower mass -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable {χ : M → ℝ} {a ε ρ k : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- Lower bound for the weight.
Include the case of infinite deficit. -/
theorem weight_ge_one (A : Flow M) (χ : M → ℝ) (a : ℝ) (he : 0 ≤ ε) (p : M) :
    1 ≤ weight A χ a ε p := by
  unfold weight
  split
  · exact le_top
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))

/-- Long interval estimate.
Divide the full integral by a positive lower mass. -/
theorem long_square {γ : ℝ → M} {I : Set ℝ} (hk : 0 < k)
    (hw : (∫⁻ u in I, weight A χ a ρ (γ u) ∂ν) < ∞) :
    ∃ L > 0, ∀ ε : ℝ, 0 ≤ ε → 2*ε ≤ ρ → ∀ D ⊆ I, k ≤ ν.real D →
      (∫⁻ u, weight A χ a ε (γ u) ^ 2 ∂((ν D)⁻¹ • ν.restrict D)) ≤
        (⨅ u : D, weight A χ a ε (γ u) ^ 2) * ENNReal.ofReal L := by
  let B := (ENNReal.ofReal k)⁻¹ * ∫⁻ u in I, weight A χ a ρ (γ u) ∂ν
  have hb : B ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hk).ne') hw.ne
  refine ⟨B.toReal+1,by positivity,?_⟩
  intro ε he hr D hd hD
  have hi : 1 ≤ (⨅ u : D, weight A χ a ε (γ u) ^ 2) :=
    le_iInf fun _ => one_le_pow₀ (weight_ge_one A χ a he _)
  have hD' : ENNReal.ofReal k ≤ ν D := by
    rw [Measure.real_def] at hD
    exact (ENNReal.ofReal_le_ofReal hD).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  rw [lintegral_smul_measure,smul_eq_mul]
  refine le_trans (b := B) ?_ ((show B ≤ ENNReal.ofReal (B.toReal+1) from
    (ENNReal.ofReal_toReal hb).symm.trans_le (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right zero_le_one))).trans (le_mul_of_one_le_left' hi))
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hD') ((lintegral_mono (fun u =>
    weight_power A χ a (n := 2) (ε := ε) (ρ := ρ) (by simpa using hr) (γ u))).trans
      (lintegral_mono_set hd))

end Flows.Anosov.Visits
