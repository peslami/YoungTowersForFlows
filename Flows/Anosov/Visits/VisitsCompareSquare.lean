module

public import Flows.Anosov.Visits.VisitsBoxTotal

/-! # Transferring the interval estimate -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable {χ : M → ℝ}
    {a ε ε₀ C L : ℝ} {D : Set ℝ} {γ γ' : ℝ → M} {ν : Measure ℝ}

/-- Comparison of normalized integrals.
Compare both infima without excluding infinite weights. -/
theorem compare_square (hm : MeasurableSet D) (he : ε ∈ Ioc (0:ℝ) ε₀)
    (hC : 0 ≤ C)
    (hg : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → |total A χ t (γ' u) - total A χ t (γ u)| ≤ C)
    (hs : (∫⁻ u, weight A χ a ε (γ u) ^ 2 ∂((ν D)⁻¹ • ν.restrict D)) ≤
      (⨅ u : D, weight A χ a ε (γ u) ^ 2) * ENNReal.ofReal L) :
    (∫⁻ u, weight A χ a ε (γ' u) ^ 2 ∂((ν D)⁻¹ • ν.restrict D)) ≤
      (⨅ u : D, weight A χ a ε (γ' u) ^ 2) * ENNReal.ofReal ((exp (C*ε₀) ^ 2)^2 * L) := by
  let K := exp (C*ε₀) ^ 2
  have hk : 0 < K := by unfold K; positivity
  have h (x y : M) (hb : ∀ t : ℝ, 0 ≤ t → |total A χ t x - total A χ t y| ≤ C) :
      weight A χ a ε x ^ 2 ≤ ENNReal.ofReal K * weight A χ a ε y ^ 2 := by
    unfold K
    rw [ENNReal.ofReal_pow (exp_pos _).le,← mul_pow]
    apply pow_le_pow_left' _ _
    exact (weight_compare hb a he.1.le).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.2 hC))) _)
  have hf : (⨅ u : D, weight A χ a ε (γ u) ^ 2) ≤
      ENNReal.ofReal K * (⨅ u : D, weight A χ a ε (γ' u) ^ 2) := by
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top]
    apply iInf_mono
    intro u
    exact h _ _ fun t ht => (abs_sub_comm _ _).trans_le (hg u u.property t ht)
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal K * weight A χ a ε (γ u) ^ 2 ∂((ν D)⁻¹ • ν.restrict D) := by
      apply lintegral_mono_ae
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem hm] with u hu
      exact h _ _ (hg u hu)
    _ ≤ ENNReal.ofReal K * ((ENNReal.ofReal K *
        (⨅ u : D, weight A χ a ε (γ' u) ^ 2)) * ENNReal.ofReal L) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hs.trans (mul_le_mul_left hf _)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hk.le]
      ring

end Flows.Anosov.Visits
