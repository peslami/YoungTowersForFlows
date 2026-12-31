module

public import Flows.Anosov.Orientation.OrientationPair

/-! # Pullback of finite partitions -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Cells
variable {M N I : Type} [MeasurableSpace M] [MeasurableSpace N]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    {μ : Measure M} {ν : Measure N} {f : M → I} {g : N → M}

/-- Preservation of entropy by pullback.
Apply the measure identity to each cell. -/
theorem pull (h : MeasurePreserving g ν μ) (hf : Measurable f) :
    H ν (f ∘ g) = H μ f := by
  unfold H mass
  rw [← h.map_eq]
  simp only [map_measureReal_apply h.measurable (hf (measurableSet_singleton _)),
    Set.preimage_comp]

end Flows.Anosov.Cells
