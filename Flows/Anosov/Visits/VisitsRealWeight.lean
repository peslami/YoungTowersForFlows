module

public import Flows.Anosov.Visits.VisitsMeasuredDeficit

/-! # Integrable real weights -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {γ : ℝ → M} {Q : Set ℝ} {ε L : ℝ}

/-- Real weight.
Take the real value of the extended weight on a reference arc. -/
def realWeight (A : Flow M) (χ : M → ℝ) (a ε : ℝ) (γ : ℝ → M) (x : ℝ) :=
  (weight A χ a ε (γ x)).toReal

omit [IsFiniteMeasure ν] in
/-- Integrable powers.
Compare each admissible power to the larger exponent. -/
theorem Visit.label_power (h : Visit χ) (hγ : AEMeasurable γ ν)
    {n : ℕ} {ρ : ℝ} (hr : n*ε ≤ ρ)
    (hi : (∫⁻ p, weight A χ a ρ p ∂ν.map γ) ≤ ENNReal.ofReal C) :
    Integrable (fun x => realWeight A χ a ε γ x ^ n) ν := by
  rw [lintegral_map' (h.weight_measurable A a ρ).aemeasurable hγ] at hi
  have hm : AEMeasurable (fun x => weight A χ a ε (γ x) ^ n) ν :=
    ((h.weight_measurable A a ε).pow_const n).comp_aemeasurable hγ
  have hb : (∫⁻ x, weight A χ a ε (γ x) ^ n ∂ν) < ∞ :=
    (lintegral_mono (fun x => weight_power A χ a hr (γ x))).trans_lt
      (hi.trans_lt ENNReal.ofReal_lt_top)
  simpa only [ENNReal.toReal_pow,realWeight] using integrable_toReal_of_lintegral_ne_top hm hb.ne

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- Integral on the original restriction.
Remove the normalization at a point of finite deficit. -/
theorem read_square {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f ν) (hL : 0 ≤ L)
    {x : ℝ} (hx : x ∈ Q) (hfin : f x ≠ ∞) (hq : ν Q ≠ 0)
    (hi : (∫⁻ y, f y ^ 2 ∂((ν Q)⁻¹ • ν.restrict Q)) ≤
      (⨅ z : Q, f z ^ 2) * ENNReal.ofReal L) :
    (∫ y in Q, (f y).toReal ^ 2 ∂ν) ≤ L * (f x).toReal ^ 2 * ν.real Q := by
  have hb := hi.trans (mul_le_mul_left (iInf_le _ (⟨x,hx⟩ : Q)) _)
  rw [lintegral_smul_measure,smul_eq_mul] at hb
  have he := mul_le_mul_right hb (ν Q)
  rw [← mul_assoc,ENNReal.mul_inv_cancel hq (measure_ne_top _ _),one_mul] at he
  have ht : ν Q * (f x ^ 2 * ENNReal.ofReal L) ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top hfin) ENNReal.ofReal_ne_top)
  have hg := ENNReal.toReal_mono ht he
  have hm : AEMeasurable (fun y => f y ^ 2) (ν.restrict Q) := hf.restrict.pow_const _
  have hn := ae_lt_top' hm (he.trans_lt (lt_top_iff_ne_top.mpr ht)).ne
  rw [← integral_toReal hm hn,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hL,ENNReal.toReal_pow] at hg
  simp only [ENNReal.toReal_pow] at hg
  unfold Measure.real
  exact hg.trans_eq (by ring)

end Flows.Anosov.Visits
