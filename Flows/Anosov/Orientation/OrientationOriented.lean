module

public import Flows.Anosov.Orientation.OrientationLift

/-! # The connected oriented double cover -/

@[expose] public section
open Set Filter Manifold Bundle MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
open _root_.Flows.Anosov.Orientation
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

set_option backward.isDefEq.respectTransparency false in
/-- Geometric orientation cover.
Combine the lifted Anosov structure and the nonexpanding projection. -/
theorem orientation_double (ha : ¬ A.Oriented) :
    ∃ (N : Type) (_ : MetricSpace N) (_ : ChartedSpace Space N)
      (B : Flow N) (p : Double M N), B.Oriented ∧ p.Short ∧ p.Lifts A B := by
  let := A.compact
  let := A.smooth
  let := A.metric
  let := A.regular
  let := A.distance
  let := Sheet.connected A ha
  let := Sheet.liftedMetric A ha
  let p : Double M (Sheet M) :=
    { proj := Sheet.base
      cont := Sheet.projection.continuous
      opened := Sheet.projection.isOpenMap
      onto := Sheet.onto
      twin := Sheet.opposite
      other := Sheet.other
      flip := Sheet.opposite_cont
      fiber := Sheet.fiber }
  refine ⟨Sheet M,inferInstance,inferInstance,Sheet.lifted A ha,p,?_,
    Sheet.nonexpanding,Sheet.act_proj A⟩
  exact ⟨fun x => (chartAt Space x).source,Sheet.dir,
    fun x => ⟨(chartAt Space x).open_source,mem_chart_source _ _,subset_rfl,x.abs_dir⟩,
    fun _ _ _ hx hy => Sheet.positive hx hy⟩

end Flows.Anosov.Flow
