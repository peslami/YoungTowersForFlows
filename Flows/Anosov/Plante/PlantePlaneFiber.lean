module

public import Flows.Anosov.Plante.PlantePlaneLine

/-! # Fibers of the development -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {x y z : G.level 0}

section
open Development
variable (D : G.Development) {u v : E} {s : Sign}

/-- Square of a signed translation.
Compose the coincidence formula twice to obtain a period. -/
theorem Development.square (h : ∀ t : E, D.π (u+t) = D.π (v+Plane.flip s t)) :
    Function.Periodic D.π ((v-u) + Plane.flip s (v-u)) := by
  intro x
  have h₁ := h (x-u)
  have h₂ := h ((v-u)+Plane.flip s (x-u))
  rw [flip_add,Plane.flip_flip] at h₂
  rw [show u+(x-u) = x by abel] at h₁
  rw [show u+(v-u+Plane.flip s (x-u)) = v+Plane.flip s (x-u) by abel,
    show v+(Plane.flip s (v-u)+(x-u)) = x+((v-u)+Plane.flip s (v-u)) by abel] at h₂
  exact (h₁.trans h₂).symm

/-- Midpoint identity.
Use cancellation of the signed and unsigned displacement. -/
theorem Development.half (h : (v-u) + Plane.flip s (v-u) = 0) :
    u + (1/2:ℝ) • (v-u) = v + Plane.flip s ((1/2:ℝ) • (v-u)) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  rcases s with ⟨b,c⟩
  cases b <;> cases c <;> ext <;> simp [Plane.flip,mirror] at * <;> linarith

/-- Triviality of the signs.
Exclude axial periods and use injectivity near the midpoint. -/
theorem Development.direct (h : ∀ t : E, D.π (u+t) = D.π (v+Plane.flip s t)) :
    s = Plane.unit := by
  by_contra hn
  have ha : ∃ a : Axis, a.label ((v-u) + Plane.flip s (v-u)) = 0 := by
    rcases s with ⟨b,c⟩
    cases b
    · cases c
      · exact (hn rfl).elim
      exact ⟨.unstable,by simp [Axis.label,Plane.flip,mirror]⟩
    exact ⟨.stable,by simp [Axis.label,Plane.flip,mirror]⟩
  obtain ⟨a,ha⟩ := ha
  let w : E := (1/2:ℝ) • (v-u)
  have hw : u + w = v + Plane.flip s w := half (D.no_axis (D.square h) ha)
  obtain ⟨V,hV,hi⟩ := D.injective (u+w)
  apply hn
  apply Plane.sign_eq
  filter_upwards [(add_zero_limit (u+w)) hV,
    (tendsto_flip s) ((add_zero_limit (u+w)) hV)] with t ht ht'
  have he := h (w+t)
  rw [flip_add,← add_assoc,← add_assoc,← hw] at he
  exact add_left_cancel (hi ht' ht he.symm)

/-- Period group.
Collect the translations preserving every value of the development. -/
def Development.periods : AddSubgroup E where
  carrier := {v | Function.Periodic D.π v}
  zero_mem' := fun w => by rw [add_zero]
  add_mem' := fun h k => Function.Periodic.add_period h k
  neg_mem' := fun h w => by rw [← sub_eq_add_neg]; exact Function.Periodic.sub_eq h w

/-- Fiber criterion.
Two parameters have the same image exactly when their difference is a period. -/
theorem Development.fiber : D.π u = D.π v ↔ u-v ∈ D.periods := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := D.signed h
    rw [D.direct hs] at hs
    intro w
    simpa only [flip_unit,show u+(w-v) = w+(u-v) by abel,
      show v+(w-v) = w by abel] using hs (w-v)
  intro h
  simpa only [add_sub_cancel] using (show Function.Periodic D.π (u-v) from h) v

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
