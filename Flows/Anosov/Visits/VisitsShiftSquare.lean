module

public import Flows.Anosov.Visits.VisitsShortSquare

/-! # The square estimate after translation -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} [MeasurableSpace M] [BorelSpace M]
    {χ : M → ℝ} {a ε ε₀ T t L : ℝ}

/-- Squared weights along an orbit.
Use the uniform bound on the time shift. -/
theorem Visit.square_translate (h : Visit χ) (A : Flow M)
    (he : ε ∈ Ioc (0:ℝ) ε₀) (ht : |t| ≤ T) (p : M) :
    weight A χ a ε (A.act t p) ^ 2 ≤
      ENNReal.ofReal (exp (2*T*ε₀) ^ 2) * weight A χ a ε p ^ 2 := by
  have hg (s : ℝ) (_ : 0 ≤ s) :
      |total A χ s (A.act t p) - total A χ s p| ≤ 2*T :=
    (h.translate A s t p).trans (by linarith)
  rw [ENNReal.ofReal_pow (exp_pos _).le,← mul_pow]
  apply pow_le_pow_left' _ _
  apply (weight_compare hg a he.1.le).trans
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.2 (by linarith [abs_nonneg t])))) _

/-- Translation of the normalized comparison.
Apply both pointwise inequalities before taking the infimum. -/
theorem Visit.shift_square (h : Visit χ) {γ γ' : ℝ → M} {D : Set ℝ} {ν : Measure ℝ}
    (hm : MeasurableSet D) (he : ε ∈ Ioc (0:ℝ) ε₀) (ht : |t| ≤ T)
    (hg : ∀ u ∈ D, γ' u = A.act t (γ u))
    (hs : (∫⁻ u, weight A χ a ε (γ u) ^ 2 ∂((ν D)⁻¹ • ν.restrict D)) ≤
      (⨅ u : D, weight A χ a ε (γ u) ^ 2) * ENNReal.ofReal L) :
    (∫⁻ u, weight A χ a ε (γ' u) ^ 2 ∂((ν D)⁻¹ • ν.restrict D)) ≤
      (⨅ u : D, weight A χ a ε (γ' u) ^ 2) * ENNReal.ofReal ((exp (2*T*ε₀) ^ 2)^2 * L) := by
  let K := exp (2*T*ε₀) ^ 2
  have hk : 0 < K := by unfold K; positivity
  have hf : (⨅ u : D, weight A χ a ε (γ u) ^ 2) ≤
      ENNReal.ofReal K * (⨅ u : D, weight A χ a ε (γ' u) ^ 2) := by
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top]
    apply iInf_mono
    intro u
    have h' := h.square_translate (a := a) A he (show |-t| ≤ T by rwa [abs_neg]) (γ' u)
    rw [hg u u.property,A.add,neg_add_cancel,A.zero] at h'
    rw [hg u u.property]
    exact h'
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal K * weight A χ a ε (γ u) ^ 2 ∂((ν D)⁻¹ • ν.restrict D) := by
      apply lintegral_mono_ae
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem hm] with u hu
      rw [hg u hu]
      exact h.square_translate A he ht _
    _ ≤ ENNReal.ofReal K * ((ENNReal.ofReal K *
        (⨅ u : D, weight A χ a ε (γ' u) ^ 2)) * ENNReal.ofReal L) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hs.trans (mul_le_mul_left hf _)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hk.le]
      ring

end Flows.Anosov.Visits
