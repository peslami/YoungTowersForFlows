module

public import Flows.Anosov.Scales.ScalesForwardSRB
public import Flows.Anosov.RelativeMotion.RelativeSRBIdentity

/-! # Selecting the direction for ordinary visits -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Relative Passage Visits Transverse Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward}
    [MeasurableSpace M] [BorelSpace M] {μ ρ : Measure M} [IsFiniteMeasure μ]

/-- Reverse direction.
Apply the reversed one-sided estimate in each exchanged disk. -/
theorem ordinary_reverse (h : Exchanged P P') (B : ∀ U ∈ P'.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (C : ∀ U ∈ P.s, MeasuredBox ρ U)
    (hc : ∀ U, ∀ hU : U ∈ P.s, LengthBounds (C U hU).σ (labels U))
    (hr : SRBIdentity P C) :
    OrdinaryDisplacements P' B := by
  obtain ⟨k,hk,ht⟩ := hr
  refine ordinary_of_bounds B (fun t => hp (-t)) (backward_ergodic he) hμ ?_
  intro W hW I c d p q hi hj hJ hpq
  obtain ⟨U,hU,rfl⟩ := h.2 W hW
  exact reversed_one_end (C U hU) (hc U hU) hk (ht U hU) hi hj hJ hpq

/-- Forward direction.
Use the corresponding estimate in each original disk. -/
theorem ordinary_forward (h : Exchanged P P') (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (C : ∀ U ∈ P'.s, MeasuredBox ρ U)
    (hc : ∀ U, ∀ hU : U ∈ P'.s, LengthBounds (C U hU).σ (labels U))
    (hr : SRBIdentity P' C) :
    OrdinaryDisplacements P B := by
  obtain ⟨k,hk,ht⟩ := hr
  refine ordinary_of_bounds B hp he hμ ?_
  intro U hU I c d p q hi hj hJ hpq
  have h' := h.1 U hU
  exact forward_one_end (C _ h') (hc _ h') hk (ht _ h') hi hj hJ hpq

end Flows.Anosov.Scales
