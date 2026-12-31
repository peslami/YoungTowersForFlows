module

public import Flows.Framework.Suspension.RectangleLaw

/-! # Standard Borel coordinates

The Borel image in the completion suffices for measurable images
of injective restrictions. The original metric need not be complete.
-/

@[expose] public section
open MeasureTheory Set Topology
namespace Flows.Framework

/-- Pullback of a standard Borel structure. Refine
the topology to make the image closed, then induce it on the domain. -/
theorem standard_of_embedding {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] {f : X → Z} (hf : MeasurableEmbedding f) :
    StandardBorelSpace X := by
  obtain ⟨t,hb,hp,hc,_⟩ := hf.measurableSet_range.isClopenable'
  let _ : TopologicalSpace X := TopologicalSpace.induced f t
  have he : IsClosedEmbedding f := ⟨⟨⟨rfl⟩,hf.injective⟩,hc⟩
  refine ⟨⟨_,⟨?_⟩,he.polishSpace⟩⟩
  rw [borel_comap,← hb.measurable_eq,hf.comap_eq]

/-- Standard Borel coordinate. Use the canonical
embedding into the metric completion. -/
theorem BorelCoordinate.standard {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (h : BorelCoordinate X) : StandardBorelSpace X := by
  obtain ⟨hb,hs,hm,_⟩ := h
  let _ : MeasurableSpace (UniformSpace.Completion X) := borel _
  let _ : BorelSpace (UniformSpace.Completion X) := ⟨rfl⟩
  exact standard_of_embedding
    ((UniformSpace.Completion.isUniformEmbedding_coe X).isEmbedding.measurableEmbedding hm)

end Flows.Framework
