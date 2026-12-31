module

public import ErgodicTheory.Suspension.LongerReturns

/-! # Return steps on the unrestricted time axis

An invertible return on the section acts on pairs of a base point and
a real time by subtracting the roof at the point of departure. The
positive lower bound makes every orbit meet the half-open tower.
-/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.Tower

variable {P : Type*} [MeasurableSpace P]

/-- Suspension data. The base return and its
inverse are everywhere defined on the chosen section. -/
structure Suspension (P : Type*) [MeasurableSpace P] where
  R : P ≃ᵐ P
  r : P → ℝ
  measurable : Measurable r
  c : ℝ
  positive : 0 < c
  lower : ∀ p, c ≤ r p

namespace Suspension
variable (D : Suspension P)

/-- Change of section. The inverse adds the
roof at the preceding point. -/
def step : (P × ℝ) ≃ᵐ (P × ℝ) where
  toFun x := (D.R x.1, x.2 - D.r x.1)
  invFun x := (D.R.symm x.1, x.2 + D.r (D.R.symm x.1))
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := (D.R.measurable.comp measurable_fst).prodMk
    (measurable_snd.sub (D.measurable.comp measurable_fst))
  measurable_invFun := (D.R.symm.measurable.comp measurable_fst).prodMk
    (measurable_snd.add (D.measurable.comp (D.R.symm.measurable.comp measurable_fst)))

/-- Time after several returns. The base moves by
the iterated map while the time loses the return sum. -/
theorem step_iterate (x : P × ℝ) (n : ℕ) :
    D.step^[n] x = (D.R^[n] x.1, x.2 - elapsed D.R D.r n x.1) := by
  induction n generalizing x with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [iterate_succ_apply, ih, iterate_succ_apply, elapsed, ← sub_sub]
    rfl

/-- Forward crossing. Nonnegative time reaches a
half-open fiber after finitely many forward steps. -/
theorem forward_hit (x : P × ℝ) (hx : 0 ≤ x.2) :
    ∃ n : ℕ, D.step^[n] x ∈ region D.r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x.2 / D.c)
  have hb := (div_lt_iff₀ D.positive).mp hn
  clear hn
  induction n generalizing x with
  | zero => simp at hb; exact False.elim (hb.not_ge hx)
  | succ n ih =>
    by_cases h : x.2 < D.r x.1
    · exact ⟨0,hx,h⟩
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    have hl : (D.step x).2 < n * D.c :=
      sub_lt_iff_lt_add.mpr (hb.trans_le (add_le_add_right (D.lower x.1) _))
    obtain ⟨k,hk⟩ := ih (D.step x) (sub_nonneg.mpr (le_of_not_gt h)) hl
    exact ⟨k+1, hk⟩

/-- Backward crossing. For negative time, the first
nonnegative height is strictly below the roof at the new base. -/
theorem backward_hit (x : P × ℝ) (hx : x.2 < 0) :
    ∃ n : ℕ, D.step.symm^[n] x ∈ region D.r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-x.2 / D.c)
  have hb := (div_lt_iff₀ D.positive).mp hn
  clear hn
  induction n generalizing x with
  | zero => simp at hb; exact False.elim (lt_asymm hx hb)
  | succ n ih =>
    by_cases h : (D.step.symm x).2 < 0
    · rw [Nat.cast_succ, add_mul, one_mul] at hb
      have hl : -(D.step.symm x).2 < n * D.c := by
        change -(x.2 + D.r (D.R.symm x.1)) < _
        rw [neg_add, ← sub_eq_add_neg]
        exact sub_lt_iff_lt_add.mpr (hb.trans_le (add_le_add_right (D.lower _) _))
      obtain ⟨k,hk⟩ := ih (D.step.symm x) h hl
      exact ⟨k+1,hk⟩
    · exact ⟨1,le_of_not_gt h, add_lt_of_neg_left _ hx⟩

end Suspension
end Flows.Framework.Tower
