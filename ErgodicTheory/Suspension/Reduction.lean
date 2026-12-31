module

public import ErgodicTheory.Suspension.ReturnOrbits

/-! # Measurable reduction to a half-open fiber

Search both directions for a representative. Uniqueness in the region
ensures that the choice of search order has no effect.
-/

@[expose] public section
open Set Function
open scoped Classical
namespace Flows.Framework.Tower.Suspension
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)

/-- Candidate at a fixed distance. Prefer a
forward representative when one occurs at this step. -/
noncomputable def candidate (n : ℕ) (x : P × ℝ) : P × ℝ :=
  if D.step^[n] x ∈ region D.r then D.step^[n] x else D.step.symm^[n] x

/-- Measurable candidates. The choice is made on the
preimage of the measurable region. -/
theorem candidate_measurable (n : ℕ) : Measurable (D.candidate n) :=
  Measurable.ite ((D.step.measurable.iterate n) (measurable_region D.measurable))
    (D.step.measurable.iterate n) (D.step.symm.measurable.iterate n)

/-- Existence of a representative. The sign of the
time determines the direction in which to search. -/
theorem hit (x : P × ℝ) : ∃ n : ℕ, D.candidate n x ∈ region D.r := by
  rcases le_or_gt 0 x.2 with h | h
  · obtain ⟨n,hn⟩ := D.forward_hit x h
    exact ⟨n,by rwa [candidate, ite_eq_left hn]⟩
  · obtain ⟨n,hn⟩ := D.backward_hit x h
    refine ⟨n,?_⟩
    unfold candidate
    split <;> assumption

/-- Reduction. Choose the first successful
candidate in the two-sided search. -/
noncomputable def reduce (x : P × ℝ) : P × ℝ :=
  D.candidate (Nat.find (D.hit x)) x

/-- Measurable reduction. Each search test is
measurable in both coordinates. -/
theorem measurable_reduce : Measurable D.reduce :=
  Measurable.find (p := fun n x => D.candidate n x ∈ region D.r)
    D.candidate_measurable (fun n => D.candidate_measurable n
      (measurable_region D.measurable)) D.hit

/-- Range of reduction. The time is nonnegative
and strictly below the new roof. -/
theorem reduce_mem (x : P × ℝ) : D.reduce x ∈ region D.r :=
  Nat.find_spec (D.hit x)

/-- Orbit of the representative. A backward candidate
is carried back to the original point by forward steps. -/
theorem same_reduce (x : P × ℝ) : D.Same x (D.reduce x) := by
  unfold reduce candidate
  split
  · exact ⟨_,0,rfl⟩
  · exact ⟨0,_,(LeftInverse.iterate D.step.apply_symm_apply _ x).symm⟩

/-- Reduction on one orbit. Uniqueness removes
the dependence on the starting coordinates. -/
theorem Same.reduce_eq {D : Suspension P} {x y : P × ℝ} (h : D.Same x y) :
    D.reduce x = D.reduce y :=
  ((D.same_reduce x).symm.trans (h.trans (D.same_reduce y))).unique
    (D.reduce_mem x) (D.reduce_mem y)

/-- Reduction inside the tower. The original point
is already a representative. -/
theorem reduce_of_mem {x : P × ℝ} (hx : x ∈ region D.r) : D.reduce x = x :=
  (D.same_reduce x).symm.unique (D.reduce_mem x) hx

end Flows.Framework.Tower.Suspension
