module

public import ErgodicTheory.Suspension.ReturnCount

/-! # Counting returns on a partially defined section

Only the departure points must belong to the domain of the return.
An arrival outside the domain is counted, and no subsequent return
is counted, regardless of how the map and roof are extended.
-/

@[expose] public section
open Set Function
open scoped Classical
namespace Flows.Framework.Tower
variable {X : Type*}

/-- Partial return data. The representatives of
the map and the roof are used only on the departure set. -/
structure PartialReturn (X : Type*) where
  F : X → X
  r : X → ℝ
  domain : Set X
  c : ℝ
  positive : 0 < c
  lower : ∀ x ∈ domain, c ≤ r x

namespace PartialReturn
variable (D : PartialReturn X)

/-- Defined iterate. The first omitted departure
is the point at index `n` itself. -/
def valid (x : X) (n : ℕ) : Prop := ∀ j < n, D.F^[j] x ∈ D.domain

/-- Completed returns. A return exactly at the
specified time is included. -/
def completed (x : X) (t : ℝ) (n : ℕ) : Prop :=
  D.valid x n ∧ elapsed D.F D.r n x ≤ t

/-- Time lower bound. Each departure contributes at
least the uniform lower bound. -/
theorem elapsed_lower {x : X} {n : ℕ} (hv : D.valid x n) :
    n * D.c ≤ elapsed D.F D.r n x := by
  rw [elapsed_eq]
  simpa using Finset.sum_le_sum (s := Finset.range n)
    (f := fun _ => D.c) (g := fun j => D.r (D.F^[j] x))
    (fun j hj => D.lower _ (hv j (Finset.mem_range.mp hj)))

/-- Earlier arrivals. All earlier returns are defined
and completed by the same time. -/
theorem earlier {x : X} {t : ℝ} {m n : ℕ} (h : D.completed x t n) (hm : m ≤ n) :
    D.completed x t m := by
  refine ⟨fun j hj => h.1 j (hj.trans_le hm), le_trans ?_ h.2⟩
  rw [elapsed_eq, elapsed_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
  exact fun j hj _ => D.positive.le.trans (D.lower _ (h.1 j (Finset.mem_range.mp hj)))

/-- Finite number of returns. A sufficiently large
index exceeds the available time even if every departure is defined. -/
theorem stop (x : X) (t : ℝ) : ∃ n : ℕ, ¬D.completed x t (n+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t / D.c)
  refine ⟨n, fun h => ?_⟩
  have he := D.earlier h (Nat.le_succ n)
  exact ((div_lt_iff₀ D.positive).mp hn).not_ge ((D.elapsed_lower he.1).trans he.2)

/-- Return count. The first incomplete positive
index determines the preceding index. -/
noncomputable def count (x : X) (t : ℝ) : ℕ := Nat.find (D.stop x t)

/-- Threshold characterization. For nonnegative times
the zeroth iterate is always completed. -/
theorem le_count (x : X) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    n ≤ D.count x t ↔ D.completed x t n := by
  constructor
  · cases n with
    | zero => exact fun _ => ⟨fun j hj => False.elim (Nat.not_lt_zero j hj),ht⟩
    | succ n => exact fun h => not_not.mp (Nat.find_min (D.stop x t) h)
  · intro h
    by_contra! hn
    exact Nat.find_spec (D.stop x t) (D.earlier h hn)

/-- Maximum in the return count formula. Both
definedness and the elapsed time restriction are necessary. -/
theorem greatest (x : X) {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest {n | D.valid x n ∧ elapsed D.F D.r n x ≤ t} (D.count x t) :=
  ⟨(D.le_count x ht _).mp le_rfl,fun n hn => (D.le_count x ht n).mpr hn⟩

/-- Linear time bound. This estimate also applies to
orbits that stop before the prescribed time. -/
theorem bound (x : X) {t : ℝ} (ht : 0 ≤ t) : (D.count x t : ℝ) ≤ t / D.c := by
  have h := (D.greatest x ht).1
  exact (le_div_iff₀ D.positive).mpr ((D.elapsed_lower h.1).trans h.2)

end PartialReturn
end Flows.Framework.Tower
