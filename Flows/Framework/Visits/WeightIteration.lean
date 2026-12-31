module

public import Flows.Framework.Visits.VisitWeight

/-! # Iteration of the one-step weight estimate

Retain the decay between visits and charge each visit at most a
constant times the small parameter times the current weight.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable {A : ℝ}

/-- Cost at one visit. The tangent inequality for
the exponential bounds the difference of the two growth factors. -/
theorem visit_cost (hA : 0 < A) (he : 0 < ε) (he' : ε ≤ 1) :
    Real.exp (ε * (A-1)) ≤ Real.exp (-ε) + (Real.exp A * A) * ε := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(ε*A)))
    (Real.exp_pos (ε*(A-1))).le
  rw [← Real.exp_add,show ε*(A-1) + -(ε*A) = -ε by ring] at h
  have hu := Real.exp_monotone (show ε*(A-1) ≤ A by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_right hu (mul_pos he hA).le]

/-- Two one-step bounds. Off the visiting set the
additive term vanishes. -/
theorem split_step (hA : 0 < A) (he : 0 < ε) (he' : ε ≤ 1)
    (hC : A ≤ C) (hC' : Real.exp A * A ≤ C) {x : X} (hw : 0 ≤ w x)
    (h : w (F x) ≤ Real.exp (ε * (A * Z.indicator (fun _ => 1) x - 1)) * w x) :
    w (F x) ≤ Real.exp (C*ε) * w x ∧
    w (F x) ≤ Real.exp (-ε) * w x + C*ε * Z.indicator w x := by
  by_cases hx : x ∈ Z
  · rw [indicator_of_mem hx,mul_one] at h
    rw [indicator_of_mem hx,← add_mul]
    refine ⟨h.trans (mul_le_mul_of_nonneg_right (Real.exp_monotone ?_) hw),
      h.trans (mul_le_mul_of_nonneg_right ((visit_cost hA he he').trans
        (add_le_add_right (mul_le_mul_of_nonneg_right hC' he.le) _)) hw)⟩
    nlinarith
  · rw [indicator_of_notMem hx,mul_zero,zero_sub,mul_neg_one] at h
    rw [indicator_of_notMem hx,mul_zero,add_zero]
    exact ⟨h.trans (mul_le_mul_of_nonneg_right (Real.exp_monotone (by nlinarith)) hw),h⟩

/-- Two estimates at all lengths. Each new term in
the visit sum occurs once. Older terms can only decrease under the
decay factor. -/
theorem iterate_steps (hC : 0 < C) (he : 0 < ε) (hw : ∀ x, 0 ≤ w x)
    {x : X} (h : ∀ j : ℕ,
      w (F (F^[j] x)) ≤ Real.exp (C*ε) * w (F^[j] x) ∧
      w (F (F^[j] x)) ≤ Real.exp (-ε) * w (F^[j] x) + C*ε * Z.indicator w (F^[j] x))
    (n : ℕ) :
    w (F^[n] x) ≤ Real.exp (C*ε*n) * w x ∧
    w (F^[n] x) ≤ Real.exp (ε*(C-1*n)) * w x + C*ε * total F Z w n x := by
  induction n with
  | zero =>
    simp only [iterate_zero_apply,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,sub_zero,
      total,Finset.range_zero,Finset.sum_empty,add_zero,le_refl,true_and]
    exact le_mul_of_one_le_left (hw x) (Real.one_le_exp_iff.mpr (mul_pos he hC).le)
  | succ n ih =>
    rw [iterate_succ_apply', total_succ,Nat.cast_succ]
    constructor
    · refine (h n).1.trans ((mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc,← Real.exp_add]
      congr 2
      ring
    · have hs := mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos (-ε)).le
      have hu := mul_le_of_le_one_left (mul_nonneg (mul_pos hC he).le
        (total_nonneg F Z hw n x)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr he.le))
      rw [mul_add,← mul_assoc _ (Real.exp _),← Real.exp_add] at hs
      rw [show -ε + ε * (C-1*n) = ε * (C-1*(n+1)) by ring] at hs
      rw [mul_add (C*ε),← add_assoc]
      exact (h n).2.trans (add_le_add_left (hs.trans (add_le_add_right hu _)) _)

end Flows.Framework.Visits
