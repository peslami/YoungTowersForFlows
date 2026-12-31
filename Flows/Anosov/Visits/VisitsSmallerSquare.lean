module

public import Flows.Anosov.Visits.VisitsInnerDeficit

/-! # Square integrals at small exponents -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε ρ : ℝ}
    {ν : Measure ℝ} {γ : ℝ → M}

/-- Uniform square estimate.
Compare the square integral with one finite integral at a larger exponent. -/
theorem Visit.smaller_square (h : Visit χ) (hγ : AEMeasurable γ ν)
    (ht : (∫⁻ u, weight A χ a ρ (γ u) ∂ν) < ∞) (he : 2*ε ≤ ρ) :
    (∫ u, realWeight A χ a ε γ u ^ 2 ∂ν) ≤
      (∫⁻ u, weight A χ a ρ (γ u) ∂ν).toReal := by
  have hm : AEMeasurable (fun u => weight A χ a ε (γ u) ^ 2) ν := ((h.weight_measurable A a ε).pow_const 2).comp_aemeasurable hγ
  have hi : (∫⁻ u, weight A χ a ε (γ u) ^ 2 ∂ν) ≤
      (∫⁻ u, weight A χ a ρ (γ u) ∂ν) :=
    lintegral_mono fun u => weight_power A χ a (n := 2) (by simpa using he) (γ u)
  have hn := ae_lt_top' hm (hi.trans_lt ht).ne
  have hb := ENNReal.toReal_mono ht.ne hi
  rw [← integral_toReal hm hn] at hb
  simp only [ENNReal.toReal_pow] at hb
  exact hb

end Flows.Anosov.Visits
