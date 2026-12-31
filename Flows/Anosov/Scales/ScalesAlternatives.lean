module

public import Flows.Anosov.Scales.ScalesCarryTest
public import Flows.Anosov.Visits.RelativeReverse
public import Flows.Anosov.RelativeMotion.RelativeCriterion

/-! # Witness alternatives on a measured atlas -/

@[expose] public section
open Set Metric Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {δ : ℝ}

/-- Absence of a witness.
Require vanishing in the prescribed short stable range. -/
def NoWitness (P : Parameters A) (h : Reference A V) (δ : ℝ) :=
  ∃ ε > 0, ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y ε → ∀ x, ¬ R.ForwardWitness h δ x

/-- Admissible discounts.
Impose the contraction inequalities for both flows at once. -/
theorem discounts (P : Parameters A) (P' : Parameters A.backward) :
    ∀ᶠ δ : ℝ in 𝓝 0, P.q * exp (2*δ) < 1 ∧ P'.q * exp (2*δ) < 1 := by
  have he (q : ℝ) (hq : q < 1) : ∀ᶠ δ : ℝ in 𝓝 0, q * exp (2*δ) < 1 := by
    have hc : Continuous (fun δ : ℝ => q * exp (2*δ)) := by fun_prop
    have h₀ : q * exp (2*(0:ℝ)) < 1 := by simpa using hq
    exact hc.continuousAt.eventually (gt_mem_nhds h₀)
  exact (he _ P.decay).and (he _ P'.decay)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]

/-- Witness alternative.
Obtain transport whenever absence fails. -/
theorem test_alternative (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hq : P.q * exp (2*δ) < 1)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hμ : μ univ = 1)
    (hm : Regime (∫ p, divergence h p ∂μ) δ) :
    NoWitness P h δ ∨ Carries P h δ := by
  let := A.compact
  have hi : Integrable (divergence h) μ :=
    (divergence_regular h hd).2.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn := signed_negative hμ hi hm true (.inl rfl)
  have hδ : 0 ≤ δ := hm.elim (fun e => e.2.ge) (fun e => e.2.le)
  obtain ⟨ε,hε,hw⟩ := carrytest P h hd hδ hq hB hp he hμ hn
  by_cases hc : Carries P h δ
  · exact Or.inr hc
  exact Or.inl ⟨ε,hε,fun R hr x hx => hc (hw R hr x hx)⟩

end Flows.Anosov.Scales
