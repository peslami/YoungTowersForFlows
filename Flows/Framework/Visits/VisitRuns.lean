module

public import Flows.Framework.Visits.Visits

/-! # Weight growth across successive visits

Keep the time just after the last visit, or zero if there was no visit.
Apply the second estimate once across the entire remaining interval.
This pays the fixed factor only once per interval without visits.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}

/-- Splitting the sum. Consecutive intervals use the
same weight evaluated along a single orbit. -/
theorem total_add (F : X → X) (Z : Set X) (w : X → ℝ) (k l : ℕ) (x : X) :
    total F Z w (k+l) x = total F Z w k x + total F Z w l (F^[k] x) := by
  unfold total
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm k j,iterate_add_apply]

/-- Orbit inequalities. Only the first estimate
at one step and the second at arbitrary lengths are needed. -/
structure Along (F : X → X) (Z : Set X) (w : X → ℝ) (C c ε : ℝ) (x : X) : Prop where
  step : ∀ k : ℕ, w (F (F^[k] x)) ≤ Real.exp (C * ε) * w (F^[k] x)
  run : ∀ k l : ℕ, 1 ≤ l →
    w (F^[l] (F^[k] x)) ≤ Real.exp (ε * (C - c * l)) * w (F^[k] x) +
      C * ε * total F Z w l (F^[k] x)

variable {x : X}

/-- End of the final interval. Equality of the two
partial weighted sums makes the additive term vanish. -/
theorem Along.finish (h : Along F Z w C c ε x) (hC : 0 < C) (he : 0 < ε)
    (hw : 0 ≤ w x) {k n : ℕ} (hk : k ≤ n)
    (hz : total F Z w n x = total F Z w k x)
    (hb : w (F^[k] x) ≤ Real.exp (ε * ((2*C+c) * count F Z n x - c*k)) * w x) :
    w (F^[n] x) ≤ Real.exp (ε * (C + (2*C+c) * count F Z n x - c*n)) * w x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  cases l with
  | zero =>
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ hw
    apply Real.exp_monotone
    apply mul_le_mul_of_nonneg_left _ he.le
    simp only [Nat.add_zero]
    linarith
  | succ j =>
    rw [total_add] at hz
    have ht := add_eq_left.mp hz
    have hr := h.run k (j+1) (Nat.succ_pos _)
    rw [ht,mul_zero,add_zero,← iterate_add_apply,add_comm (j+1) k] at hr
    refine hr.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← Real.exp_add]
    push_cast
    congr 2
    ring

/-- Growth in terms of the visit count. Each visit
closes the previous interval and contributes one step of growth. -/
theorem Along.growth (h : Along F Z w C c ε x) (hC : 0 < C) (he : 0 < ε)
    (hw : 0 ≤ w x) (n : ℕ) :
    w (F^[n] x) ≤ Real.exp (ε * (C + (2*C+c) * count F Z n x - c*n)) * w x := by
  have last (m : ℕ) : ∃ k ≤ m, total F Z w m x = total F Z w k x ∧
      w (F^[k] x) ≤ Real.exp (ε * ((2*C+c) * count F Z m x - c*k)) * w x := by
    induction m with
    | zero => exact ⟨0,le_rfl,rfl,by simp [count,total]⟩
    | succ m ih =>
      obtain ⟨k,hk,hz,hb⟩ := ih
      by_cases hm : F^[m] x ∈ Z
      · refine ⟨m+1,le_rfl,rfl,?_⟩
        rw [iterate_succ_apply']
        refine (h.step m).trans ((mul_le_mul_of_nonneg_left
          (h.finish hC he hw hk hz hb) (Real.exp_pos _).le).trans_eq ?_)
        rw [← mul_assoc,← Real.exp_add,Nat.cast_add,Nat.cast_one]
        unfold count
        rw [total_succ,indicator_of_mem hm]
        congr 2
        ring
      · refine ⟨k,hk.trans (Nat.le_succ m),?_,?_⟩
        · rw [total_succ,indicator_of_notMem hm,add_zero,hz]
        · unfold count
          rw [total_succ,indicator_of_notMem hm,add_zero]
          exact hb
  obtain ⟨k,hk,hz,hb⟩ := last n
  exact h.finish hC he hw hk hz hb

end Flows.Framework.Visits
