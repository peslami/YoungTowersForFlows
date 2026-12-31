module

public import Flows.Anosov.Records.RecordsProjection
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Integrating by the preceding label -/

@[expose] public section
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {ν : Measure X} {w : X → ℝ} {Z E : Set X}
    {ι : J → Type} (D : ∀ j, Stopping ν (ι j)) (M : J → ℝ) {label : X → J}

/-- Initial weighted measure.
Restrict the label measure before inserting the density. -/
def initialWeight (ν : Measure X) (w : X → ℝ) (Z : Set X) :=
  (ν.restrict Z).withDensity fun x => ENNReal.ofReal (w x)

/-- Mass on a measurable set.
Integrate over the intersection with the starting set. -/
theorem initial_apply (he : MeasurableSet E) (hw : Integrable w ν)
    (hn : ∀ᵐ x ∂ν, 0 ≤ w x) :
    initialWeight ν w Z E = ENNReal.ofReal (∫ x in E ∩ Z, w x ∂ν) := by
  rw [initialWeight,withDensity_apply _ he,Measure.restrict_restrict he,
    ofReal_integral_eq_lintegral_ofReal hw.integrableOn (ae_restrict_of_ae hn)]

/-- Integration by labels.
Group starting points with the same preceding record. -/
theorem bind_eq_mixture (h : Measurable label) (hw : Integrable w ν)
    (hn : ∀ᵐ x ∂ν, 0 ≤ w x) :
    (initialWeight ν w Z).bind (fun x => (D (label x)).triples (M (label x))) =
      mixture D M (fun j => ∫ x in (label ⁻¹' {j}) ∩ Z, w x ∂ν) := by
  let f := fun j => (D j).triples (M j)
  have hf : Measurable f := measurable_of_countable _
  rw [← Measure.bind_map h.aemeasurable hf.aemeasurable]
  ext1 S hS
  rw [Measure.bind_apply hS hf.aemeasurable,lintegral_countable',
    mixture,Measure.sum_apply _ hS]
  refine tsum_congr fun j => ?_
  rw [Measure.map_apply h (measurableSet_singleton j),initial_apply
    (h (measurableSet_singleton j)) hw hn,smul_apply,smul_eq_mul,mul_comm]

end Flows.Anosov.Records
