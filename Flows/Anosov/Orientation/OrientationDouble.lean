module

public import Flows.Anosov.Plante.PlanteProduct

/-! # Two-sheeted extensions -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov
variable {M N : Type} [MetricSpace M] [MetricSpace N]

/-- Double projection.
Require an open continuous projection and a continuous exchange of the two points in every fiber. -/
structure Double (M N : Type) [MetricSpace M] [MetricSpace N] where
  proj : N → M
  cont : Continuous proj
  opened : IsOpenMap proj
  onto : Function.Surjective proj
  twin : N → N
  other : ∀ x, twin x ≠ x
  flip : Continuous twin
  fiber : ∀ x y, proj x = proj y ↔ x = y ∨ x = twin y

section
open Double
/-- Nonexpanding projection.
Bound the base distance by the distance of the lifts. -/
def Double.Short (p : Double M N) := ∀ x y, dist (p.proj x) (p.proj y) ≤ dist x y

variable (p : Double M N)

/-- Projection of the opposite point.
Use the description of the fiber. -/
@[simp] theorem Double.twin_proj (x : N) : p.proj (p.twin x) = p.proj x :=
  (p.fiber _ _).mpr (.inr rfl)

/-- Involution on each fiber.
The opposite point differs from the given point. -/
@[simp] theorem Double.twice (x : N) : p.twin (p.twin x) = x :=
  ((p.fiber _ _).mp (p.twin_proj _ |>.trans (p.twin_proj x))).resolve_right (p.other _)

/-- Sheet exchange.
Use the same involution for both directions of the homeomorphism. -/
def Double.swap : N ≃ₜ N where
  toFun := p.twin
  invFun := p.twin
  left_inv := p.twice
  right_inv := p.twice
  continuous_toFun := p.flip
  continuous_invFun := p.flip

variable [ChartedSpace Space M] [ChartedSpace Space N] {A : Flow M} {B : Flow N}

/-- Lift of an action.
Require the projection to intertwine the actions at equal times. -/
def Double.Lifts (A : Flow M) (B : Flow N) : Prop :=
  ∀ t x, p.proj (B.act t x) = A.act t (p.proj x)

variable {p}

/-- Commutation with sheet exchange.
Use injectivity of the time map and the two-point fiber. -/
theorem Double.Lifts.twin (h : p.Lifts A B) (t : ℝ) (x : N) :
    B.act t (p.twin x) = p.twin (B.act t x) := by
  apply Or.resolve_left ((p.fiber _ _).mp (by rw [h,h,twin_proj]))
  intro he
  apply p.other x
  simpa only [B.add,neg_add_cancel,B.zero] using congrArg (B.act (-t)) he

end
end Flows.Anosov
