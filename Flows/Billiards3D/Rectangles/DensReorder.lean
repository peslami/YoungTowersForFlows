import Flows.Billiards3D.Rectangles.DensOrder

/-! # DensReorder -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Put the two futures first in the successive
almost-everywhere statements. -/
theorem reorder {P : (X × Y) × (X × Y) → Prop}
    (h : ∀ᵐ p ∂(μ.prod ν).prod (μ.prod ν), P p) :
    ∀ᵐ x ∂μ, ∀ᵐ u ∂μ, ∀ᵐ y ∂ν, ∀ᵐ v ∂ν, P ((x,y),(u,v)) := by
  let ρ := (μ.prod ν).prod (μ.prod ν)
  let A := toMeasurable ρ {p | ¬P p}
  have hm : MeasurableSet A := measurableSet_toMeasurable _ _
  have ha : ∀ᵐ p ∂ρ, p ∉ A := by
    rw [ae_iff]
    simp only [not_not]
    change ρ A = 0
    unfold A
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod ha)] with x hx
  have hu : ∀ᵐ p ∂μ.prod ν, ∀ᵐ y ∂ν, ((x,y),p) ∉ A :=
    (Measure.ae_ae_comm (p := fun y p => ((x,y),p) ∉ A)
      (hm.compl.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).mp hx
  filter_upwards [Measure.ae_ae_of_ae_prod hu] with u h'
  have hy : ∀ᵐ y ∂ν, ∀ᵐ v ∂ν, ((x,y),(u,v)) ∉ A :=
    (Measure.ae_ae_comm (p := fun v y => ((x,y),(u,v)) ∉ A)
      (hm.compl.preimage ((measurable_const.prodMk measurable_snd).prodMk
        (measurable_const.prodMk measurable_fst)))).mp h'
  filter_upwards [hy] with y hv
  filter_upwards [hv] with v hv'
  exact not_not.mp fun hn =>
    hv' (subset_toMeasurable ρ {p | ¬P p} (show ((x,y),(u,v)) ∈ {p | ¬P p} from hn))

end Flows.Billiards3D.Section.Density
