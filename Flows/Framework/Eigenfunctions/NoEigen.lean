module

public import Flows.Framework.Eigenfunctions.EigenModulus
public import Flows.Framework.Eigenfunctions.EigenBox

/-! # Ergodicity and exclusion of nonconstant eigenfunctions -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
variable {Z : Set X} {C c γ D β α : ℝ}

/-- Lemma 7.2 (Ergodicity and eigenfunctions).
The four-corner obstruction applies on the symbolic suspension.
Projection gives the conclusions for the original flow. -/
theorem no_eigen (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α) :
    V.D.flow.Ergodic V.towerMeasure ∧
      V.D.flow.EigenConstants V.towerMeasure V.tower_preserves ∧
      ψ.Ergodic V.phaseMeasure ∧ ψ.EigenConstants V.phaseMeasure V.phase_invariant.2 := by
  let _ : IsFiniteMeasure V.towerMeasure := ⟨V.tower_mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.phaseMeasure := ⟨V.phase_invariant.1.trans_lt ENNReal.one_lt_top⟩
  have ht : V.D.flow.EigenConstants V.towerMeasure V.tower_preserves := by
    apply V.tower_constants_of_exclusion
    intro b W U hb hx he
    exact V.eigen_nonvanishing_false H hD hb hx he
  have hp := V.phase_constants ht
  exact ⟨ht.ergodic,ht,hp.ergodic,hp⟩

end
end Flows.Framework.YoungStructure.Realization
