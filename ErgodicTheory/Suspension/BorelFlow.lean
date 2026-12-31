module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Measurable real actions -/

@[expose] public section
namespace Flows.Framework

/-- Borel flow. The action is jointly measurable
in time and phase point. -/
structure BorelFlow (M : Type*) [MeasurableSpace M] where
  act : ℝ → M → M
  measurable : Measurable (Function.uncurry act)
  zero : ∀ x, act 0 x = x
  add : ∀ s t x, act (s + t) x = act s (act t x)

end Flows.Framework
