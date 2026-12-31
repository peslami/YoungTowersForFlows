module

public import Flows.Anosov.Visits.VisitsCost

/-! # Terminal control of interval weights -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε t C ρ K D τ : ℝ}
    {μ ν : Measure M} {Q : Set M}

/-- Finiteness at terminal points.
Transfer the almost everywhere finiteness by the passage comparison. -/
theorem terminal_finite [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Flow M) (hF : Continuous F) (hK : 0 < K) (ht : 0 < τ)
    (hT : ∀ E, MeasurableSet E → K*μ.real (A.act t ⁻¹' E) ≤ ν.real E)
    (hi : (∫⁻ x, (improper A F x)^τ ∂ν) ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, improper A F (A.act t x) ≠ ∞ := by
  have h₁ : Measurable (A.act t) :=
    (A.joint.comp (continuous_const.prodMk continuous_id)).measurable
  have h₂ := ((improper_measurable A hF).comp h₁).pow_const τ
  have hh := terminal A hF hK hT hi
  filter_upwards [ae_lt_top h₂ (hh.trans_lt ENNReal.ofReal_lt_top).ne] with x hx he
  exact hx.ne (by simp [he, ENNReal.top_rpow_of_pos ht])

/-- Interval weight bound.
Reduce the square estimate to two terminal integrals and the comparison of past visits. -/
theorem Visit.interval_bound [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Visit χ) (hF : Continuous F) (ht : 0 ≤ t) (he : 0 ≤ ε) (hr : 4*ε ≤ ρ)
    (hD : 0 ≤ D) (hτ : 0 < τ) (hd : ρ*D ≤ τ) (hK : 0 < K) (hC : 0 < C)
    (hn : ν univ = 1)
    (hp : ∀ y ∈ Q, deficit A χ a y ≠ ∞ → ∀ᵐ x ∂μ, improper A F (A.act t x) ≠ ∞ →
      ∀ u : ℝ, 0 ≤ u → u ≤ t → total A χ u y - total A χ u x ≤ loss A F D (A.act t x))
    (hT : ∀ E, MeasurableSet E → K*μ.real (A.act t ⁻¹' E) ≤ ν.real E)
    (hi : (∫⁻ x, (improper A F x)^τ ∂ν) ≤ ENNReal.ofReal C)
    (hw : (∫⁻ x, weight A χ a ρ x ∂ν) ≤ ENNReal.ofReal C) :
    let E := max C (exp τ * (1+C))
    (∫⁻ x, weight A χ a ε x ^ 2 ∂μ) ≤
      (⨅ y : Q, weight A χ a ε y ^ 2) * ENNReal.ofReal (K⁻¹*(E+E)) := by
  let E := max C (exp τ * (1+C))
  have hc : C ≤ E := le_max_left _ _
  apply h.expanded ht he hr hK (hC.trans_le hc) _ (loss_measurable A hF D) _ hT _
    (hw.trans (ENNReal.ofReal_le_ofReal hc))
  · intro x
    exact mul_nonneg hD (add_nonneg zero_le_one posLog_nonneg)
  · intro y hy hy'
    filter_upwards [hp y hy hy', terminal_finite A hF hK hτ hT hi] with x hx hf
    exact hx hf
  refine (loss_integral A hn hd hi).trans ?_
  have hg := ENNReal.ofReal_le_ofReal (show exp τ * (1+C) ≤ E from le_max_right _ _)
  rwa [ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_add zero_le_one hC.le,
    ENNReal.ofReal_one] at hg


end Flows.Anosov.Visits
