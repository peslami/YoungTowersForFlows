module

public import Flows.Framework.ReturnMaps.PlaqueCoding

/-! # The section chart on futures and symbolic pasts -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework
open Tower Past
variable {S X Y ι M : Type*} [MetricSpace Y]
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}

/-- Section on the geometric rectangle.
The future domain consists of points with all forward returns.
On each strip the section hit acts separately on the two plaque
coordinates. -/
structure PlaqueSection (P : SectionMap ψ S) (X Y ι : Type*) [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι] where
  F : X → X
  label : X → ι
  pre : ι → X → X
  length : ι → ℕ
  point : X × Y → S
  stable : ShrinkingPlaque Y ι
  prev : S → S
  inverse : LeftInverse prev P.f
  past : Measurable prev
  future : Measurable F
  symbol : Measurable label
  chart : Measurable point
  positive : ∀ i, 0 < length i
  inside : ∀ i x, label (pre i x) = i
  right : ∀ i x, F (pre i x) = x
  hit : ∀ x y, P.f^[length (label x)] (point (x,y)) = point (F x,stable.e (label x) y)

namespace PlaqueSection
variable (D : PlaqueSection P X Y ι)

/-- Total section length. Count the original
section steps along consecutive returns. -/
def steps (D : PlaqueSection P X Y ι) : ℕ → X → ℕ
  | 0, _ => 0
  | n+1, x => D.length (D.label x) + D.steps n (D.F x)

variable [CompleteSpace Y] [BorelSpace Y] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSingletonClass ι] [Countable ι]

/-- Lift to symbolic pasts. The chart sends a
sequence to its limit on the stable plaque. Different sequences
can project to the same point. -/
noncomputable def symbolic (y : Y) : MapSection P X ι where
  F := D.F
  label := D.label
  pre := D.pre
  length := D.length
  point p := D.point (p.1,D.stable.project y p.2)
  prev := D.prev
  inverse := D.inverse
  past := D.past
  future := D.future
  symbol := D.symbol
  chart := by
    let _ : BorelSpace ι := ⟨by
      exact le_antisymm (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
        (fun s _ => s.to_countable.measurableSet)⟩
    exact D.chart.comp (measurable_fst.prodMk
      ((D.stable.continuous_project y).measurable.comp measurable_snd))
  positive := D.positive
  inside := D.inside
  right := D.right
  hit x a := by rw [D.hit,D.stable.push]

/-- Unchanged cylinder length. Symbolic lifting
changes only the stable coordinate. -/
theorem steps_eq (y : Y) (n : ℕ) (x : X) : (D.symbolic y).steps n x = D.steps n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [MapSection.steps,steps,ih]; rfl

end PlaqueSection
end Flows.Framework
