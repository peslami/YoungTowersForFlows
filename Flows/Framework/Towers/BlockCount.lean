module

public import Flows.Framework.Towers.BlockReturns

/-! # Counting complete blocks of returns

The equivalence of domains accounts for returns to points from
which no further return is defined. It also applies to arrivals
at exactly the observation time.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
namespace Tower

/-- Splitting elapsed time. The second part begins
after all the returns in the first part. -/
theorem elapsed_split (F : X → X) (r : X → ℝ) (k n : ℕ) (x : X) :
    elapsed F r (k+n) x = elapsed F r k x + elapsed F r n (F^[k] x) := by
  induction k generalizing x with
  | zero => simp [elapsed]
  | succ k ih =>
    rw [Nat.succ_add,elapsed,ih,elapsed,iterate_succ_apply,add_assoc]

/-- Block time. Summing the grouped clock gives
the original clock after the corresponding number of steps. -/
theorem elapsed_blocks (F : X → X) (r : X → ℝ) (k n : ℕ) (x : X) :
    elapsed (F^[k]) (elapsed F r k) n x = elapsed F r (k*n) x := by
  induction n generalizing x with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed,ih,Nat.mul_succ,Nat.add_comm,elapsed_split]

namespace PartialReturn
variable (D : PartialReturn X)

/-- Block validity. A block is defined exactly
when every one of its constituent departures is defined. -/
theorem valid_blocks (k n : ℕ) (x : X) :
    (∀ j < n, D.valid ((D.F^[k])^[j] x) k) ↔ D.valid x (k*n) := by
  induction n with
  | zero => simp [valid]
  | succ n ih =>
    rw [Nat.mul_succ]
    constructor
    · intro h j hj
      by_cases he : j < k*n
      · exact ih.mp (fun i hi => h i (Nat.lt_succ_of_lt hi)) j he
      have ha := h n (Nat.lt_succ_self n) (j-k*n) (by omega)
      rwa [← iterate_mul,← iterate_add_apply,Nat.sub_add_cancel (by omega)] at ha
    · intro h j hj i hi
      rw [← iterate_mul,← iterate_add_apply]
      exact h _ (by have := Nat.mul_le_mul_left k (Nat.le_of_lt_succ hj); omega)

/-- Exact count. Only full blocks can contribute
to the new count. The original count is divided with remainder. -/
theorem count_blocks (k : ℕ) (hk : 0 < k) (U : PartialReturn X)
    (hf : U.F = D.F^[k]) (hr : U.r = elapsed D.F D.r k)
    (hd : ∀ x, x ∈ U.domain ↔ D.valid x k) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    U.count x t = D.count x t / k := by
  have he (n : ℕ) : n ≤ U.count x t ↔ n ≤ D.count x t / k := by
    rw [U.le_count x ht,Nat.le_div_iff_mul_le hk,Nat.mul_comm n k,D.le_count x ht]
    simp only [completed,hf,hr,elapsed_blocks]
    exact and_congr (by
      change (∀ j < n, U.F^[j] x ∈ U.domain) ↔ _
      rw [hf]
      simp only [hd]
      exact D.valid_blocks k n x) Iff.rfl
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

end PartialReturn
end Tower
end Flows.Framework
