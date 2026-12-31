module

public import Flows.Anosov.Orientation.OrientationAtlas

/-! # Smooth structure on the orientation cover -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]

/-- Atlas data.
Use the lifted patches for the charted space construction. -/
def core (M : Type) [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M] :
    ChartedSpaceCore Space (Sheet M) where
  atlas := range patch
  chartAt := patch
  mem_chart_source := mem
  chart_mem_atlas := mem_range_self
  open_source := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact open_change x y
  continuousOn_toFun := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ((chartAt Space x.base).symm.trans (chartAt Space y.base)).continuousOn.mono
      (fun _ h => ⟨h.1,h.2.1⟩)

/-- Topology of the cover.
Take the topology induced by the lifted patches. -/
instance topology : TopologicalSpace (Sheet M) := (core M).toTopologicalSpace
/-- Charted space.
Use the lifted coordinates at each point. -/
instance charts : ChartedSpace Space (Sheet M) := (core M).toChartedSpace

/-- Description of atlas members.
Recover the center of each lifted chart. -/
theorem atlas_chart {e : OpenPartialHomeomorph (Sheet M) Space} (he : e ∈ atlas Space (Sheet M)) :
    ∃ x, e = chartAt Space x := by
  change e ∈ ⋃ (p : PartialEquiv (Sheet M) Space) (h : p ∈ range patch),
    {(core M).openPartialHomeomorph p h} at he
  obtain ⟨_,⟨x,rfl⟩,h⟩ := mem_iUnion₂.mp he
  exact ⟨x,h⟩

/-- Smoothness of lifted charts.
Restrict the smooth base transitions to the lifted overlap. -/
instance smooth [IsManifold I₃ ∞ M] : IsManifold I₃ ∞ (Sheet M) where
  compatible := by
    intro e f he hf
    obtain ⟨x,rfl⟩ := atlas_chart he
    obtain ⟨y,rfl⟩ := atlas_chart hf
    let a := (chartAt Space x.base).symm.trans (chartAt Space y.base)
    let b := (chartAt Space x).symm.trans (chartAt Space y)
    have ha : a ∈ contDiffGroupoid ∞ I₃ := (contDiffGroupoid ∞ I₃).compatible
      (chart_mem_atlas Space x.base) (chart_mem_atlas Space y.base)
    have hs : b.source ⊆ a.source := fun _ h => ⟨h.1,h.2.1⟩
    apply (contDiffGroupoid ∞ I₃).mem_of_eqOnSource
      (closedUnderRestriction' ha b.open_source)
    refine ⟨?_,fun _ _ => rfl⟩
    change b.source = (a.restr b.source).source
    rw [a.restr_source' _ b.open_source,inter_eq_self_of_subset_right hs]

end Flows.Anosov.Orientation.Sheet
