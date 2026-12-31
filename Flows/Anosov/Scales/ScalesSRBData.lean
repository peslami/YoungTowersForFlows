module

public import Flows.Anosov.Scales.ScalesMeanDirection
public import Flows.Anosov.Scales.ScalesExchangeParameters
public import Flows.Anosov.Visits.TransverseLengthComparison

/-! # Comparison of one marginal with length -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward}
    [MeasurableSpace M] {ρ : Measure M}

/-- Vertical comparison.
Specify an invariant ergodic measure with the required stable marginal bounds. -/
def VerticalComparison (P : Parameters A) :=
  ∃ ρ : Measure M, (∀ t, MeasurePreserving (A.act t) ρ ρ) ∧ Visits.Ergodic A ρ ∧
    ∀ U ∈ P.s, ∃ C : MeasuredBox ρ U, LengthBounds C.σ (labels U)

/-- Horizontal comparison.
Use the same condition with the other marginal. -/
def HorizontalComparison (P : Parameters A) :=
  ∃ ρ : Measure M, (∀ t, MeasurePreserving (A.act t) ρ ρ) ∧ Visits.Ergodic A ρ ∧
    ∀ U ∈ P.s, ∃ C : MeasuredBox ρ U, LengthBounds C.ν (labels U)

/-- Reversal of comparison.
Exchange the two factors of the transverse measure. -/
theorem Exchanged.vertical (h : Exchanged P P') (hc : HorizontalComparison P) :
    VerticalComparison P' := by
  obtain ⟨ρ,hp,he,hC⟩ := hc
  refine ⟨ρ,fun t => hp (-t),backward_ergodic he,?_⟩
  intro W hW
  obtain ⟨U,hU,rfl⟩ := h.2 W hW
  obtain ⟨C,hc⟩ := hC U hU
  exact ⟨exchange_measured C,hc⟩

end Flows.Anosov.Scales
