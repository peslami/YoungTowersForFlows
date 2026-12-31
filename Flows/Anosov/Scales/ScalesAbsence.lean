module

public import Flows.Anosov.Equilibrium.EquilibriumStableBound
public import Flows.Anosov.RelativeMotion.RelativeRigidity

/-! # Displacements in the absence of a witness -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {v : Reference A V} {δ : ℝ}

/-- Proportionality to a transverse measure.
Verify the lower strip estimate needed in the rigidity argument. -/
theorem NoWitness.identity (h : NoWitness P v δ)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : Regime (∫ x, divergence v x ∂μ) δ) (hq : P.q * exp (2*δ) < 1)
    (hn : ¬ A.JointlyIntegrable) (hc : VerticalComparison P) :
    ∃ ρ : Measure M, ∃ C : ∀ U ∈ P.s, MeasuredBox ρ U,
      (∀ U, ∀ hU : U ∈ P.s, LengthBounds (C U hU).σ (labels U)) ∧ SRBIdentity P C := by
  obtain ⟨ε,hε,hw⟩ := h
  obtain ⟨ρ,hρ,heρ,hC⟩ := hc
  choose C hl using hC
  refine ⟨ρ,C,hl,?_⟩
  exact P.rigidity v hd hn hq hB hp he hμ hm hε (fun R _ hr x => hw R hr x)
    C hρ heρ (stable_bound_atlas C hl)

/-- Absence of a forward witness.
Use ordinary displacements in reversed time. -/
theorem NoWitness.reverse_displacements (h : NoWitness P v δ)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : Regime (∫ x, divergence v x ∂μ) δ) (hq : P.q * exp (2*δ) < 1)
    (hn : ¬ A.JointlyIntegrable) (hc : VerticalComparison P) (hs : Exchanged P P') :
    ∀ B : ∀ U ∈ P'.s, MeasuredBox μ U, OrdinaryDisplacements P' B := by
  obtain ⟨ρ,C,hl,hr⟩ := h.identity hd hB hp he hμ hm hq hn hc
  exact fun B => ordinary_reverse hs B hp he hμ C hl hr

/-- Absence of a reversed witness.
Use ordinary displacements in forward time. -/
theorem NoWitness.forward_displacements (h : NoWitness P' (reverse_reference v) δ)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ) (hq : P'.q * exp (2*δ) < 1)
    (hn : ¬ A.JointlyIntegrable) (hc : HorizontalComparison P) (hs : Exchanged P P') :
    ∀ B : ∀ U ∈ P.s, MeasuredBox μ U, OrdinaryDisplacements P B := by
  have hn' : ¬ A.backward.JointlyIntegrable := mt (joint_backward A).mp hn
  obtain ⟨ε,hε,hw⟩ := h
  obtain ⟨ρ,hρ,heρ,hC⟩ := hs.vertical hc
  choose C hl using hC
  have ht (t : ℝ) : MeasurePreserving (A.act t) ρ ρ := by
    simpa only [Flow.backward_act,neg_neg] using hρ (-t)
  have hr := P'.rigidity_backward v (reverse_reference v) hd hn' hq hδ
    (hs.measured hB) hp (backward_ergodic he) hμ hm hε
    (fun R _ hr x hx => hw R hr x hx.2) C ht heρ (stable_bound_atlas C hl)
  exact fun B => ordinary_forward hs B hp he hμ C hl hr

end Flows.Anosov.Scales
