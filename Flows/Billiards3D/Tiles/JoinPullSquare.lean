import Flows.Billiards3D.Tiles.JoinLocalTriples

/-! # Passing to the support of the first marginal -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- Transfer of the square estimates.
Pulling the coordinate function and the restricted set back together
retains both constants of the subsquare estimates. -/
theorem SquareBounds.pull {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {f : Y → X}
    {I : Set X} {F : X → Plane} {δ c D : ℝ}
    (h : SquareBounds (μ.restrict I) F u b δ c D)
    (hf : MeasurePreserving f ν μ) (hi : MeasurableSet I) :
    SquareBounds (ν.restrict (f ⁻¹' I)) (F ∘ f) u b δ c D := by
  have ht := hf.restrict_preimage hi
  have he : ν.restrict (f ⁻¹' I) univ = μ.restrict I univ :=
    ht.measure_preimage MeasurableSet.univ.nullMeasurableSet
  refine ⟨h.measurable.comp hf.measurable, h.positive.trans_eq he.symm,?_,?_⟩
  · have ha := h.inside
    rw [← ht.map_eq] at ha
    exact ae_of_ae_map ht.aemeasurable ha
  intro p d hd hs
  rw [he,preimage_comp,ht.measure_preimage (h.measurable (square_measurable _ _)).nullMeasurableSet]
  exact h.bounds p d hd hs

end Flows.Billiards3D.Section
