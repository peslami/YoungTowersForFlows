module

public import Flows.Anosov.Visits.VisitsExpansion

/-! # Squared weights on a set expanded by the flow -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε t C ρ K : ℝ}
    {μ ν : Measure M} {L : M → ℝ} {Q : Set M}

/-- Infimum estimate.
Integrate before taking the infimum over reference points. -/
theorem Visit.interval (h : Visit χ) (ht : 0 ≤ t) (he : 0 ≤ ε) (hr : 4*ε ≤ ρ)
    (hC : 0 < C) (hL : ∀ p, 0 ≤ L p)
    (hp : ∀ y ∈ Q, deficit A χ a y ≠ ∞ → ∀ᵐ x ∂μ, ∀ u : ℝ, 0 ≤ u → u ≤ t →
      total A χ u y - total A χ u x ≤ L (A.act t x))
    (hm : (∫⁻ x, ENNReal.ofReal (exp (ρ*L (A.act t x))) + weight A χ a ρ (A.act t x) ∂μ)
      ≤ ENNReal.ofReal C) :
    (∫⁻ x, weight A χ a ε x ^ 2 ∂μ) ≤ (⨅ y : Q, weight A χ a ε y ^ 2) * ENNReal.ofReal C := by
  have hc := (ENNReal.ofReal_pos.mpr hC).ne'
  rw [← ENNReal.div_le_iff hc ENNReal.ofReal_ne_top]
  apply le_iInf
  intro y
  rw [ENNReal.div_le_iff hc ENNReal.ofReal_ne_top]
  by_cases hy : deficit A χ a (y:M) = ∞
  · simp [weight,hy,hc,ENNReal.top_mul]
  have hw : weight A χ a ε (y:M) ^ 2 ≠ ∞ := by
    simp only [weight,hy,ite_false]
    finiteness
  refine le_trans ?_ (mul_le_mul_right hm (weight A χ a ε (y:M) ^ 2))
  rw [← lintegral_const_mul' _ _ hw]
  apply lintegral_mono_ae
  filter_upwards [hp y y.property hy] with x hx
  exact h.square ht hy he hr (hL _) hx

/-- Expansion estimate.
Transfer the cost and weight bounds from the terminal measure. -/
theorem Visit.expanded [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Visit χ) (ht : 0 ≤ t) (he : 0 ≤ ε) (hr : 4*ε ≤ ρ)
    (hK : 0 < K) (hC : 0 < C) (hL : ∀ p, 0 ≤ L p) (hm : Measurable L)
    (hp : ∀ y ∈ Q, deficit A χ a y ≠ ∞ → ∀ᵐ x ∂μ, ∀ u : ℝ, 0 ≤ u → u ≤ t →
      total A χ u y - total A χ u x ≤ L (A.act t x))
    (hT : ∀ E, MeasurableSet E → K*μ.real (A.act t ⁻¹' E) ≤ ν.real E)
    (hl : (∫⁻ x, ENNReal.ofReal (exp (ρ*L x)) ∂ν) ≤ ENNReal.ofReal C)
    (hw : (∫⁻ x, weight A χ a ρ x ∂ν) ≤ ENNReal.ofReal C) :
    (∫⁻ x, weight A χ a ε x ^ 2 ∂μ) ≤
      (⨅ y : Q, weight A χ a ε y ^ 2) * ENNReal.ofReal (K⁻¹*(C+C)) := by
  have h₁ : Measurable (fun x => ENNReal.ofReal (exp (ρ*L x))) :=
    (measurable_const.mul hm).exp.ennreal_ofReal
  have h₂ : Measurable (A.act t) :=
    (A.joint.comp (continuous_const.prodMk continuous_id)).measurable
  apply h.interval ht he hr (by positivity) hL hp
  have hg := transfer_integral hK h₂ hT (h₁.add (h.weight_measurable A a ρ))
  simp only [Pi.add_apply] at hg
  rw [lintegral_add_left h₁] at hg
  have hh := mul_le_mul_right (hg.trans (add_le_add hl hw)) (ENNReal.ofReal K⁻¹)
  rwa [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hK.ne',
    ENNReal.ofReal_one,one_mul,← ENNReal.ofReal_add hC.le hC.le,
    ← ENNReal.ofReal_mul (by positivity)] at hh


end Flows.Anosov.Visits
