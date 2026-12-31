module

public import Flows.Anosov.Orientation.OrientationMixing
public import Flows.Anosov.Orientation.OrientationGenerator
public import Flows.Anosov.Orientation.OrientationDistance

/-! # Anosov structure on the orientation cover -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    (A : Flow M) (ha : ¬ A.Oriented)

/-- Lifted metric.
Use connectedness and the smooth lifted inner product to define distance. -/
@[instance_reducible] def liftedMetric : MetricSpace (Sheet M) :=
  letI := A.compact
  letI := connected A ha
  letI := A.smooth
  letI := A.metric
  letI := A.regular
  metric

set_option backward.isDefEq.respectTransparency false in
/-- Lifted Anosov flow.
Use the projected tangent action to retain both lines and the original exponential bounds. -/
def lifted :
    letI := liftedMetric A ha
    Flow (Sheet M) := by
  let := A.compact
  let := connected A ha
  let := A.smooth
  let := A.metric
  let := A.regular
  let := liftedMetric A ha
  refine
    { compact := compact
      connected := connected A ha
      smooth := smooth
      metric := tangent
      regular := regular
      distance := distance
      act := act A
      zero := zero A
      add := add A
      joint := joint A
      spatial := spatial A
      X := field A
      generator := generator A
      trajectories := trajectories A
      nonzero := fun x => A.nonzero x.base
      stable := fun x => A.stable x.base
      unstable := fun x => A.unstable x.base
      stable_line := line A.stable_line
      unstable_line := line A.unstable_line
      splitting := fun x => A.splitting x.base
      invariant := ?_
      hyperbolic := ?_ }
  · intro t x v
    obtain ⟨h₁,h₂⟩ := A.invariant t x.base v
    exact ⟨h₁.trans (projected_derivative A t x v (fun y w => w ∈ A.stable y)).symm,
      h₂.trans (projected_derivative A t x v (fun y w => w ∈ A.unstable y)).symm⟩
  obtain ⟨C,c,hC,hc,h⟩ := A.hyperbolic
  refine ⟨C,c,hC,hc,fun t ht x => ?_⟩
  obtain ⟨h₁,h₂⟩ := h t ht x.base
  constructor
  · intro v hv
    exact (projected_derivative A t x v
      (fun _ w => ‖w‖ ≤ C * Real.exp (-c*t) * ‖v‖)).mpr (h₁ v hv)
  intro v hv
  exact (projected_derivative A (-t) x v
    (fun _ w => ‖w‖ ≤ C * Real.exp (-c*t) * ‖v‖)).mpr (h₂ v hv)

end Flows.Anosov.Orientation.Sheet
