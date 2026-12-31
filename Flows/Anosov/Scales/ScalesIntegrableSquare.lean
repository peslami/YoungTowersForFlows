module

public import Flows.Anosov.Records.RecordsCircuitContinuous

/-! # Integrating the squared circuit -/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Square integrability.
Use the compact support in the four label coordinates. -/
theorem integrable_square (U : Passage.Box A)
    {μ : Measure ((ℝ × ℝ × ℝ) × ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ᵐ p ∂μ, p.1.1 ∈ labels U ∧ p.1.2.1 ∈ labels U ∧
      p.2.1 ∈ labels U ∧ p.2.2 ∈ labels U) :
    Integrable (fun p => ((A.coefficients U.b).time p.1.1 p.1.2.1 p.2.1 p.2.2)^2) μ := by
  let π : (ℝ × ℝ × ℝ) × ℝ × ℝ → (ℝ × ℝ) × ℝ × ℝ :=
    fun p => ((p.1.1,p.1.2.1),p.2)
  have hm : Measurable π := by unfold π; fun_prop
  let D := (labels U ×ˢ labels U) ×ˢ labels U ×ˢ labels U
  have hk : IsCompact (labels U) := isCompact_closedBall _ _
  have hD : IsCompact D := (hk.prod hk).prod (hk.prod hk)
  have ha : ∀ᵐ p ∂μ.map π, p ∈ D := by
    apply (ae_map_iff hm.aemeasurable hD.measurableSet).mpr
    filter_upwards [h] with p hp
    exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
  have hi := ((Records.circuit_on_labels U).pow 2).integrableOn_compact
    (μ := μ.map π) hD
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ha] at hi
  exact hi.comp_measurable hm

end Flows.Anosov.Scales
