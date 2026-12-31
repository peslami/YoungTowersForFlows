module

public import ErgodicTheory.Spectral.TimeSquare
public import Flows.Framework.Eigenfunctions.NoEigen

/-! # Late time averages on the normalized suspension -/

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
open TimeMeans
variable {Z : Set X} {C c γ D β α : ℝ}

/-- For Lemma 7.3. Time means on the suspension.
Fix the final observable and the radius before taking the limit.
Only the final observable must have integral zero. -/
theorem tower_time_mean (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (g : Lp ℝ 2 V.towerMeasure) (hg : (∫ x, g x ∂V.towerMeasure) = 0) (A : ℝ) :
    Tendsto (fun R => sSup {z : ℝ | ∃ f : Lp ℝ 2 V.towerMeasure, ‖f‖ ≤ A ∧
      z = R⁻¹ * ∫ t in R..2*R, |∫ x, f x * g (V.D.flow.act t x) ∂V.towerMeasure| ^ 2})
      atTop (𝓝 0) := by
  let _ : IsFiniteMeasure V.towerMeasure := ⟨V.tower_mass.trans_lt ENNReal.one_lt_top⟩
  exact timeMean (fun f => V.tower_continuous f) (V.no_eigen H hD).2.1 g hg A

end
end Flows.Framework.YoungStructure.Realization
