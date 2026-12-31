module

public import Flows.Framework.Recovery.RecoveryDepth

/-! # Exponential estimates at a fixed recovery depth -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}
variable {v : ℕ × ℕ → ℝ}

/-- Integrated piece bounds.
The central mean, central differences and outer pieces have
different estimates before grouping. At shell index `i+1` the
inner edge lies at the central radius plus `i`. -/
structure PieceBounds (v : ℕ × ℕ → ℝ) (C c q B : ℝ) (N : ℕ) : Prop where
  mean : v (0,0) ≤ C*Real.exp (-c*q)
  diff : ∀ j : ℕ, v (j+1,0) ≤ C*Real.exp (C*q-c*(N+j : ℝ))
  outer : ∀ j i : ℕ, v (j,i+1) ≤
    C*Real.exp (C*q+C*(N+j : ℝ)-c*(B*(N+j : ℝ)+i))

/-- Decay of an assigned piece.
Use the initial return count to absorb growth in the scale.
For positive shells first absorb the growth in the number of
returns by the inner radius. -/
theorem Parameters.piece_le (h : Parameters C c A B) (hq : 1 ≤ q)
    (hv : PieceBounds v C c q B ⌈A*q⌉₊) (p : ℕ × ℕ) :
    v p ≤ C*Real.exp c * Real.exp (-(c/2)*(q+(place ⌈A*q⌉₊ p).1)) := by
  have hc := h.rate
  have hC := h.constant
  rw [mul_assoc,← Real.exp_add]
  rcases p with ⟨j, _|i⟩
  · cases j with
    | zero =>
      refine hv.mean.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      simp only [place,ite_true,Nat.cast_zero,add_zero]
      nlinarith
    | succ j =>
      refine (hv.diff j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      simp only [place,Prod.mk.injEq,Nat.succ_ne_zero,false_and,ite_false,Nat.cast_add,
        Nat.cast_succ,add_zero]
      linarith [h.initial_bound hq j,mul_pos hc (show 0 < q by linarith)]
  · refine (hv.outer j i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    simp only [place,Prod.mk.injEq,Nat.succ_ne_zero,and_false,ite_false,Nat.cast_add,Nat.cast_succ]
    linarith [h.initial_bound hq j,mul_le_mul_of_nonneg_right h.shell
      (show 0 ≤ (⌈A*q⌉₊ : ℝ)+j by positivity),mul_pos hc (show 0 < q by linarith),
      mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) i)]

/-- Cost of the label count.
Reserve half the remaining exponent to pay for the finite
number of labels at a given depth. -/
theorem label_cost (hc : 0 < c) (hq : 1 ≤ q) (k : ℕ) :
    ((k : ℝ)+1) * Real.exp (-(c/2)*(q+k)) ≤
      (4/c) * Real.exp (-(c/4)*(q+k)) := by
  have he : (k : ℝ)+1 ≤ 4/c * Real.exp (c/4*(q+k)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [Real.add_one_le_exp (c/4*(q+k)),mul_le_mul_of_nonneg_left hq hc.le]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  ring_nf

/-- For Lemma 8.1. Combined depth estimate.
Sum the assigned pieces and fill the unused labels with zero. -/
theorem Parameters.group_le (h : Parameters C c A B) (hq : 1 ≤ q)
    (hv : PieceBounds v C c q B ⌈A*q⌉₊) (k : ℕ) :
    ∑ e ∈ Finset.range (k+1), grouped ⌈A*q⌉₊ 0 v k e ≤
      (C*Real.exp c*(4/c)) * Real.exp (-(c/4)*(q+k)) := by
  have hc := h.rate
  have hC := h.constant
  have he (e : ℕ) : grouped ⌈A*q⌉₊ 0 v k e ≤ C*Real.exp c * Real.exp (-(c/2)*(q+k)) := by
    by_cases hy : (k,e) ∈ range (place ⌈A*q⌉₊)
    · obtain ⟨p,hp⟩ := hy
      simpa only [hp] using (assigned ⌈A*q⌉₊ 0 v p).le.trans (h.piece_le hq hv p)
    rw [unused _ _ hy]
    positivity
  refine (Finset.sum_le_sum (fun e _ => he e)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_left_comm,mul_assoc (C*Real.exp c)]
  exact mul_le_mul_of_nonneg_left (label_cost hc hq k) (by positivity)

end
end Flows.Framework.Recovery
