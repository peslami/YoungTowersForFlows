/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from TauCeti.Probability.Martingale.Convergence for moving intersections.
-/
import TauCeti.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-! # Correlations against sets measurable in decreasing algebras -/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal
noncomputable section
namespace FlowEntropy
variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
variable {e : X ≃ᵐ X}

theorem tendsto_down (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    {F : ℕ → MeasurableSpace X} (hF : Antitone F) (hle : F 0 ≤ mX) :
    Tendsto (fun n => eLpNorm (μ[f | F n] - μ[f | ⨅ i, F i]) 1 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_condExp_iInf hF hle f

theorem moving_inter [IsFiniteMeasure μ] {F : ℕ → MeasurableSpace X}
    (hF : Antitone F) (hle : F 0 ≤ mX)
    (htail : ∀ s : Set X, MeasurableSet[⨅ n, F n] s → μ s = 0 ∨ μ s = 1)
    {A : Set X} (ha : MeasurableSet A) {C : ℕ → Set X} (hc : ∀ n, MeasurableSet[F n] (C n))
    {b : ℝ} (hmass : ∀ n, μ.real (C n) = b) :
    Tendsto (fun n => μ.real (A ∩ C n)) atTop (𝓝 (μ.real A * b)) := by
  let f : X → ℝ := A.indicator 1
  have hf : Integrable f μ := (integrable_const (1:ℝ)).indicator ha
  have hconst := TauCeti.MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one
    ((iInf_le F 0).trans hle) htail f
  have hlim : Tendsto (fun n => (eLpNorm (μ[f | F n] - μ[f | ⨅ i, F i]) 1 μ).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_down μ f hF hle)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
  intro n
  have hn : F n ≤ mX := (hF (Nat.zero_le n)).trans hle
  have h1 : ∫ x in C n, μ[f | F n] x ∂μ = μ.real (A ∩ C n) := by
    rw [setIntegral_condExp hn hf (hc n)]
    unfold f
    rw [setIntegral_indicator ha,inter_comm]
    simp
  have h2 : ∫ x in C n, μ[f | ⨅ i, F i] x ∂μ = μ.real A * b := by
    rw [setIntegral_congr_ae (hn _ (hc n)) (hconst.mono fun _ h _ => h),
      setIntegral_const,smul_eq_mul,hmass n,mul_comm]
    exact congrArg (· * b) (integral_indicator_one ha)
  have hg : Integrable (μ[f | F n] - μ[f | ⨅ i, F i]) μ :=
    integrable_condExp.sub integrable_condExp
  rw [← h1,← h2,← integral_sub integrable_condExp.integrableOn integrable_condExp.integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_le_integral hg.norm (ae_of_all _ fun _ => norm_nonneg _)).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]

end FlowEntropy
end
