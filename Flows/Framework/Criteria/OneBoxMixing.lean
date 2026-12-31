module

public import Flows.Framework.Mixing.Main
public import Flows.Framework.Displacement.OneBoxConditions

/-! # Exponential mixing from one box -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

/-- Proposition 4.1 (Mixing from a single box).
Fix the band width and the exponent of the error estimates
before applying the main theorem. -/
theorem YoungStructure.Realization.mixing_of_star (V : T.Realization)
    {Z : Set X} {C c γ η : ℝ} (U : Visits.Family T.F Z T.ν)
    (hz : MeasurableSet Z) (hp : 0 < T.ν Z) (hη : 0 < η) (hc : 0 < c) (hg : 0 < γ)
    (star : F5Star T.B.shift T.ν V.stableMeasure Z U.densities η C c γ)
    (ht : T.ExponentialTail) (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate ψ V.phaseMeasure ℝ a b P d ∧
      CorrelationRate ψ V.phaseMeasure ℂ a b (4*P) d := by
  have h := V.conditions U hz hp hη (show (0:ℝ) < 1/8 by norm_num)
    (by norm_num) one_pos hc hg star
  exact (V.main U h ht).2.1 a b ha ha' hb hb'

end
end Flows.Framework
