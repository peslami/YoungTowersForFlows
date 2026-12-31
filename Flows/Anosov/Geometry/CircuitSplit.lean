module

public import Flows.Anosov.Plante.CircuitLine
public import Flows.Anosov.Geometry.CircuitSection

/-! # Subdivision of circuits inside an adapted flow box -/

@[expose] public section
noncomputable section
open Set
namespace Flows.Anosov.Flow.Adapted
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
    {I J : Set ℝ} {x x' y y' : ℝ}

/-- Subdivision of a circuit.
Every rectangle in the disk has integrable coefficients along its sides.
Subdivide in either coordinate without an additional regularity assumption. -/
theorem subdivision (hb : A.Adapted b)
    (hd : ∀ u ∈ I ×ˢ J, (u,(0:ℝ)) ∈ b.target)
    (hi : OrdConnected I) (hj : OrdConnected J)
    (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hy' : y' ∈ J) :
    let ω := A.coefficients b
    (∀ z ∈ I, ω.time x x' y y' = ω.time x z y y' + ω.time z x' y y') ∧
    (∀ z ∈ J, ω.time x x' y y' = ω.time x x' y z + ω.time x x' z y') := by
  intro ω
  have hr := (hb.continuous_coefficients hd).regular hi hj
  constructor
  · intro z hz
    exact ω.split_x x x' y y' z (hr.horizontal x hx z hz y hy)
      (hr.horizontal z hz x' hx' y hy) (hr.horizontal x hx z hz y' hy')
      (hr.horizontal z hz x' hx' y' hy')
  intro z hz
  exact ω.split_y x x' y y' z (hr.vertical x hx y hy z hz)
    (hr.vertical x hx z hz y' hy') (hr.vertical x' hx' y hy z hz)
    (hr.vertical x' hx' z hz y' hy')

end Flows.Anosov.Flow.Adapted
