module

public import Flows.Framework.Obstructions.ObstructionContradictionReal

/-! # Real Hölder tests for the suspension -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
    (y₀ : Y) {χ : ℝ → ℝ} {b c : ℝ}
local notation "Z" => (X × (ℕ → ι)) × ℝ

/-- Measurable phase observable.
Projection to the future and height is measurable with the given product structure. -/
theorem measurable_observable (h : Cutoff χ T.c) (b : ℝ) :
    Measurable (observable (ι := ι) χ (phaseTest T y₀ b)) :=
  measurable_test h ((phaseTest_measurable T y₀ b).comp measurable_fst)

/-- Centered complex obstruction.
Exponential decay of the centered correlation would give the product
of the two spatial integrals as a constant for the uncentered estimate. -/
theorem centered_obstruction
    (hn : ¬ ∃ a : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖uncentered V χ (phaseTest T y₀ b) (phaseTest T y₀ (-b)) t - a‖ ≤ C * Real.exp (-c*t)) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖correlation V.D.flow V.towerMeasure (observable χ (phaseTest T y₀ b))
        (observable χ (phaseTest T y₀ (-b))) t‖ ≤ C * Real.exp (-c*t) := by
  rintro ⟨C,hC⟩
  exact hn ⟨(∫ w, observable χ (phaseTest T y₀ b) w ∂V.towerMeasure) *
    (∫ w, observable χ (phaseTest T y₀ (-b)) w ∂V.towerMeasure),C,hC⟩

/-- Real tests for the same rate.
The pair of components and their bounds are independent of the metric on the past. -/
theorem real_obstruction (h : Cutoff χ T.c)
    (hn : ¬ ∃ a : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖uncentered V χ (phaseTest T y₀ b) (phaseTest T y₀ (-b)) t - a‖ ≤ C * Real.exp (-c*t)) :
    ∃ (u v : Z → ℝ) (K L : ℝ),
      Component u (observable χ (phaseTest T y₀ b)) ∧
      Component v (observable χ (phaseTest T y₀ (-b))) ∧
      Measurable u ∧ Measurable v ∧
      (∀ [MetricSpace (ℕ → ι)], HolderControl u T.ζ K ∧ HolderControl v T.ζ L) ∧
      ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        |correlation V.D.flow V.towerMeasure u v t| ≤ C * Real.exp (-c*t) := by
  let _ : IsFiniteMeasure V.towerMeasure := ⟨V.tower_mass.trans_lt ENNReal.one_lt_top⟩
  have hb (a : ℝ) (w : Z) : ‖observable χ (phaseTest T y₀ a) w‖ ≤ 1 :=
    test_bound h (phaseTest_bound T y₀ a) (w.1.1,w.2)
  have hF := measurable_observable y₀ h b
  have hG := measurable_observable y₀ h (-b)
  obtain ⟨u,v,hu,hv,he⟩ := real_pair V.D.flow hF (hb b) hG (hb (-b))
    (centered_obstruction V y₀ hn)
  obtain ⟨K,hK⟩ := observable_holder T y₀ b h
  obtain ⟨L,hL⟩ := observable_holder T y₀ (-b) h
  exact ⟨u,v,K,L,hu,hv,hu.measurable hF,hv.measurable hG,
    fun [_] => ⟨hu.holder hK,hv.holder hL⟩,he⟩

end
end Flows.Framework.YoungStructure.Obstruction
