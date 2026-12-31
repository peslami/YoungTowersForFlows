module

public import ErgodicTheory.Suspension.ReturnSteps

/-! # Representatives of return orbits

Two coordinates describe the same suspension point precisely when some
forward steps from them coincide. Translating both times equally
preserves this relation.
-/

@[expose] public section
open Set Function
namespace Flows.Framework.Tower.Suspension
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)

/-- Common return orbit. Both indices count
forward changes of section. -/
def Same (x y : P × ℝ) : Prop :=
  ∃ n m : ℕ, D.step^[n] x = D.step^[m] y

variable {D} {x y z : P × ℝ}

/-- Symmetry. Interchange the two indices. -/
theorem Same.symm (h : D.Same x y) : D.Same y x := by
  obtain ⟨n,m,e⟩ := h
  exact ⟨m,n,e.symm⟩

/-- Transitivity. Advance to a common iterate of
the intermediate point. -/
theorem Same.trans (h : D.Same x y) (k : D.Same y z) : D.Same x z := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := k
  refine ⟨c+a,b+d,?_⟩
  rw [iterate_add_apply, iterate_add_apply, e, ← f, ← iterate_add_apply,
    ← iterate_add_apply, add_comm c b]

/-- Forward comparability. Injectivity cancels the
common number of changes of section. -/
theorem Same.compare (h : D.Same x y) :
    (∃ n : ℕ, D.step^[n] x = y) ∨ (∃ n : ℕ, D.step^[n] y = x) := by
  obtain ⟨a,b,e⟩ := h
  rcases le_total b a with h | h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply] at e
    exact .inl ⟨n,D.step.injective.iterate b e⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply] at e
    exact .inr ⟨n,D.step.injective.iterate a e.symm⟩

/-- No second visit. Once the height is below the
roof, every positive forward step gives negative height. -/
theorem no_second (D : Suspension P) (hx : x ∈ region D.r) (n : ℕ) :
    (D.step^[n+1] x).2 < 0 := by
  induction n with
  | zero => exact sub_neg.mpr hx.2
  | succ n ih =>
    rw [iterate_succ_apply']
    exact sub_neg.mpr (ih.trans (D.positive.trans_le (D.lower _)))

/-- Uniqueness in the tower. The upper endpoint of
each fiber belongs to the next fiber at height zero. -/
theorem Same.unique (h : D.Same x y) (hx : x ∈ region D.r) (hy : y ∈ region D.r) :
    x = y := by
  rcases h.compare with ⟨_|n,rfl⟩ | ⟨_|n,rfl⟩
  · rfl
  · exact False.elim ((D.no_second hx n).not_ge hy.1)
  · rfl
  · exact False.elim ((D.no_second hy n).not_ge hx.1)

/-- Translation before reduction. The base
coordinate stays fixed and the time may leave its fiber. -/
def move (t : ℝ) (x : P × ℝ) : P × ℝ := (x.1, x.2 + t)

/-- Translation on the orbit. Each elapsed sum
depends only on the base point. -/
theorem Same.translate (h : D.Same x y) (t : ℝ) : D.Same (move t x) (move t y) := by
  have hm (p : P × ℝ) (n : ℕ) : D.step^[n] (move t p) = move t (D.step^[n] p) := by
    rw [D.step_iterate, D.step_iterate]
    simp only [move, add_sub_right_comm]
  obtain ⟨n,m,e⟩ := h
  exact ⟨n,m,by rw [hm, hm, e]⟩

end Flows.Framework.Tower.Suspension
