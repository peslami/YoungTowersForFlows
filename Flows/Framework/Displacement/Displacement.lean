module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Displacement for the two origins

The return identity at the stable and unstable origins suffices for Lemma 3.1.
No injectivity of the projection or first-return property is required.
-/

@[expose] public section

namespace Flows.Framework

variable {X Y : Type*}

/-- Displacement. The shift `s` carries the unstable origin
to the stable origin. The order of the four terms fixes the sign. -/
def displacement (s : X → Y → ℝ) (x x' : X) (y v : Y) : ℝ :=
  s x' v - s x v - s x' y + s x y

/-- Change of origins. Separate changes in the two coordinates
leave the displacement unchanged. -/
theorem displacement_add (s : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) :
    displacement (fun x y => s x y + a x + b y) = displacement s := by
  funext x x' y v
  unfold displacement
  ring

/-- Lemma 3.1 (Self-similarity). Here `f` is the inverse branch, `e` the stable
map on this strip, and `a` and `b` the return times at the two origins. -/
theorem selfsimilar (s : X → Y → ℝ) (f : X → X) (e : Y → Y)
    (a : X → ℝ) (b : Y → ℝ)
    (h : ∀ x y, a (f x) = b y + s x (e y) - s (f x) y) (x x' : X) (y v : Y) :
    displacement s (f x) (f x') y v = displacement s x x' (e y) (e v) := by
  unfold displacement
  linarith only [h x y, h x v, h x' y, h x' v]

end Flows.Framework
