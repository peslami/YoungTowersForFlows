module

public import Flows.Anosov.Scales.ScalesAlternatives
public import Flows.Anosov.RelativeMotion.ScalesReverseJacobian

/-! # Cases for the sign of the mean -/

@[expose] public section
open Set Metric Real MeasureTheory Filter
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M}

/-- Ergodicity of the reversed flow.
Use the negative of each test time. -/
theorem backward_ergodic (he : Visits.Ergodic A μ) : Visits.Ergodic A.backward μ := by
  intro s hs h
  exact he s hs (fun t => by simpa only [Flow.backward_act,neg_neg] using h (-t))

variable [BorelSpace M] [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {V : Volume M} {δ : ℝ}

/-- Cases of the mean.
Distinguish the negative mean from the two tests needed at zero mean. -/
theorem cases_of_mean (P : Parameters A) (P' : Parameters A.backward)
    (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hq : P.q * exp (2*δ) < 1) (hq' : P'.q * exp (2*δ) < 1)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hB' : ∀ U ∈ P'.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hμ : μ univ = 1)
    (hm : Regime (∫ p, divergence h p ∂μ) δ) :
    NoWitness P h δ ∨
    ((∫ p, divergence h p ∂μ) < 0 ∧ δ = 0 ∧ Carries P h 0) ∨
    ((∫ p, divergence h p ∂μ) = 0 ∧ 0 < δ ∧ Carries P h δ ∧
      (NoWitness P' (reverse_reference h) δ ∨ Carries P' (reverse_reference h) δ)) := by
  rcases test_alternative P h hd hq hB hp he hμ hm with hw|hw
  · exact Or.inl hw
  rcases hm with ⟨hm,rfl⟩|⟨hm,hδ⟩
  · exact Or.inr (.inl ⟨hm,rfl,hw⟩)
  have hn : (∫ p, divergence (reverse_reference h) p ∂μ) = 0 := by
    rw [backward_mean h (reverse_reference h),hm,neg_zero]
  exact Or.inr (.inr ⟨hm,hδ,hw,test_alternative P' (reverse_reference h) hd hq' hB'
    (fun t => hp (-t)) (backward_ergodic he) hμ (.inr ⟨hn,hδ⟩)⟩)

end Flows.Anosov.Scales
