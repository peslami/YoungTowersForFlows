module

public import Flows.Framework.ReturnMaps.SeparationMetric

/-! # Borel structure of the separation metric

A measurable injective itinerary into the countable alphabet shift
has measurable inverse on its image. Thus the induced topology
recovers the original measurable space of futures.
-/

@[expose] public section
open Set Filter Function Topology PiNat
namespace Flows.Framework
variable {X ι : Type*} {a : X → ℕ → ι} {r : ℝ}
open MeasureTheory UniformSpace
variable [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace X] [StandardBorelSpace X]

/-- Borel coordinate from an itinerary. The
completion can add futures, but the original futures form a Borel
subset of that completion. -/
theorem separation.coordinate (ha : Measurable a) (hi : Injective a)
    (hr : 0 < r) (hs : r < 1) :
    let _ := metric hi hr hs
    BorelCoordinate X := by
  let _ := metric hi hr hs
  let _ : BorelSpace ι := ⟨by
    exact le_antisymm (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
      (fun s _ => s.to_countable.measurableSet)⟩
  have he : IsEmbedding a := ⟨⟨rfl⟩,hi⟩
  let _ := he.secondCountableTopology
  let _ : BorelSpace X := ⟨by
    rw [he.eq_induced,borel_comap,← BorelSpace.measurable_eq,(ha.measurableEmbedding hi).comap_eq]⟩
  refine ⟨inferInstance,inferInstance,?_,?_⟩
  · let _ : MeasurableSpace (Completion X) := borel _
    let _ : BorelSpace (Completion X) := ⟨rfl⟩
    exact ((Completion.continuous_coe X).measurable.measurableEmbedding
      (Completion.coe_injective X)).measurableSet_range
  · intro x y
    exact (le_pow hr hs (show a x ∈ cylinder (a y) 0 by simp)).trans (pow_zero r).le

end Flows.Framework
