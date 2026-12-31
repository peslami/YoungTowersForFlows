module

public import Flows.Anosov.Equilibrium.AppendixWeakMeasure

/-! # The holonomy between weak stable plaques -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j k : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Time shift between transversals.
Use zero off the label interval to make the shear global. -/
def slideTime (U : Passage.Box A) (j k : ℝ) : ℝ → ℝ :=
  (labels U).indicator (fun y => (outer_origin U).D j y - (outer_origin U).D k y)

/-- Measurability of the time shift. -/
theorem slide_meas (hj : j ∈ labels U) (hk : k ∈ labels U) :
    Measurable (slideTime U j k) := by
  classical
  have he : ContinuousOn (fun y => (outer_origin U).D j y - (outer_origin U).D k y)
      (labels U) := by
    have g := (plaqueTime_continuous hj 0).sub (plaqueTime_continuous hk 0)
    apply g.congr
    intro y _
    simp [plaqueTime]
  convert he.measurable_piecewise (continuousOn_const (c := 0)) measurableSet_closedBall using 1
  funext y
  by_cases hy : y ∈ labels U <;> simp [slideTime,hy]

/-- Weak stable holonomy.
Translate each time fiber, holding the stable label fixed. -/
def slide (U : Passage.Box A) (j k : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1,z.2+slideTime U j k z.1)

/-- Preservation of the product before weighting. -/
theorem slide_preserves (hj : j ∈ labels U) (hk : k ∈ labels U) :
    MeasurePreserving (slide U j k) ((H.second U).prod volume) ((H.second U).prod volume) := by
  exact (MeasurePreserving.id (H.second U)).skew_product
    (g := fun y t => t + slideTime U j k y) (measurable_snd.add ((slide_meas hj hk).comp measurable_fst))
    (ae_of_all _ (fun y => (measurePreserving_add_right volume (slideTime U j k y)).map_eq))

/-- Embedding by the fiber translation. -/
theorem slide_embedding (hj : j ∈ labels U) (hk : k ∈ labels U) :
    MeasurableEmbedding (slide U j k) := by
  have hh : Measurable (slide U j k) :=
    measurable_fst.prodMk (measurable_snd.add ((slide_meas hj hk).comp measurable_fst))
  apply hh.measurableEmbedding
  rintro ⟨y,s⟩ ⟨x,t⟩ h
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  exact Prod.ext rfl (add_right_cancel he)

/-- The two points belong to the same horizontal strong arc. -/
theorem slide_height (hy : y ∈ labels U) (j k t : ℝ) :
    plaqueTime U k (slide U j k (y,t)).2 y = plaqueTime U j t y := by
  simp only [plaqueTime,slide,slideTime,indicator_of_mem hy]
  ring

end ProductFamilies
end Flows.Anosov.Equilibrium
