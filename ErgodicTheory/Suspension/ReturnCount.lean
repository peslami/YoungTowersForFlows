module

public import ErgodicTheory.Suspension.Suspension

/-! # The number of returns up to a nonnegative time

The half-open convention counts a return at its exact arrival time.
For a point above the base the initial height is added to the time
before counting.
-/

@[expose] public section
open Set Function
namespace Flows.Framework.Tower.Suspension
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)

/-- Next arrival. The next increment is the roof
at the current iterate. -/
theorem elapsed_next (p : P) (n : ℕ) :
    elapsed D.R D.r (n+1) p = elapsed D.R D.r n p + D.r (D.R^[n] p) := by
  rw [elapsed_eq, elapsed_eq, Finset.sum_range_succ]

/-- Strict increase. Each new return contributes
at least the positive lower bound. -/
theorem elapsed_strict (p : P) : StrictMono fun n => elapsed D.R D.r n p := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [D.elapsed_next]
  exact lt_add_of_pos_right _ (D.positive.trans_le (D.lower _))

/-- First arrival after a time. This also holds at
negative times, when the first positive arrival suffices. -/
theorem later (p : P) (t : ℝ) : ∃ n : ℕ, t < elapsed D.R D.r (n+1) p := by
  rcases le_or_gt 0 t with h | h
  · obtain ⟨n,hn⟩ := D.forward_hit (p,t) h
    rw [D.step_iterate] at hn
    refine ⟨n,?_⟩
    rw [D.elapsed_next,add_comm]
    exact sub_lt_iff_lt_add.mp hn.2
  · exact ⟨0, by simpa [elapsed] using h.trans (D.positive.trans_le (D.lower p))⟩

/-- Return count. For nonnegative times the
index immediately before the first strictly later arrival is the last
completed return. -/
noncomputable def count (p : P) (t : ℝ) : ℕ := Nat.find (D.later p t)

/-- Measurability of the count. Each threshold
depends measurably on both time and the point on the section. -/
theorem measurable_count : Measurable (uncurry D.count) :=
  measurable_find (p := fun x : P × ℝ => fun n => x.2 < elapsed D.R D.r (n+1) x.1)
    (fun x => D.later x.1 x.2) fun n => measurableSet_lt measurable_snd
      ((measurable_elapsed D.R.measurable D.measurable (n+1)).comp measurable_fst)

/-- Maximum characterization. A return is completed
exactly when its index does not exceed the count. -/
theorem le_count (p : P) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    n ≤ D.count p t ↔ elapsed D.R D.r n p ≤ t := by
  constructor
  · cases n with
    | zero => exact fun _ => ht
    | succ n => exact fun h => le_of_not_gt (Nat.find_min (D.later p t) h)
  · intro h
    by_contra! hn
    exact (Nat.find_spec (D.later p t)).not_ge
      (((D.elapsed_strict p).monotone (Nat.succ_le_of_lt hn)).trans h)

/-- Position after the last completed return. The
height is the time remaining after subtracting the completed roofs. -/
theorem reduce_count (p : P) {t : ℝ} (ht : 0 ≤ t) :
    D.reduce (p,t) = (D.R^[D.count p t] p, t - elapsed D.R D.r (D.count p t) p) := by
  let n := D.count p t
  have hs : D.Same (p,t) (D.step^[n] (p,t)) := ⟨n,0,rfl⟩
  rw [hs.reduce_eq, D.step_iterate]
  apply D.reduce_of_mem
  have hn : t < elapsed D.R D.r (n+1) p := Nat.find_spec (D.later p t)
  rw [D.elapsed_next, add_comm] at hn
  exact ⟨sub_nonneg.mpr ((D.le_count p ht n).mp le_rfl),sub_lt_iff_lt_add.mpr hn⟩

/-- Forward suspension formula. The return count
uses the initial height and the elapsed time together. -/
theorem advance_count {x : P × ℝ} (hx : x ∈ region D.r) {t : ℝ} (ht : 0 ≤ t) :
    let n := D.count x.1 (x.2+t)
    D.flow.act t x = (D.R^[n] x.1, x.2+t - elapsed D.R D.r n x.1) := by
  change D.advance t x = _
  rw [advance, ite_eq_left hx]
  exact D.reduce_count x.1 (add_nonneg hx.1 ht)

end Flows.Framework.Tower.Suspension
