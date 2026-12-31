module

public import Flows.Anosov.Sections.SectionVisitChain

/-! # Iteration of the weighted estimates -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
variable {W w u : ℕ → ℝ} {m H C ε D : ℝ}

/-- Iterating the two bounds.
The last term only sums contributions at the designated visits. -/
theorem iterate_chain (he : 0 ≤ ε) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ i, W (i+1) ≤ exp (H * ε) * W i ∧
      W (i+1) ≤ exp (-(m * ε)) * W i + D * u i) (n : ℕ) :
    W n ≤ exp (H * ε * n) * W 0 ∧
      W n ≤ exp (-(m * ε * n)) * W 0 + D * ∑ i ∈ Finset.range n, u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm he))
    constructor
    · apply (hs n).1.trans
      refine (mul_le_mul_of_nonneg_left ih.1 (exp_pos _).le).trans_eq ?_
      rw [← mul_assoc,← exp_add,Nat.cast_succ,mul_add,mul_one,add_comm]
    apply (hs n).2.trans
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show -(m * ε * (↑n + 1)) = -(m * ε) + -(m * ε * n) by ring, exp_add]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih.2 (exp_pos _).le) _).trans ?_
    have ht := mul_le_of_le_one_left
      (mul_nonneg hD (Finset.sum_nonneg (s := Finset.range n) (fun i _ => hu i))) h
    linarith only [ht]

/-- Contribution of a visit.
The exponential difference is bounded by the upper duration times
the exponent, with a factor independent of the return time. -/
theorem visit_step {t a s r W V w u : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (ha : 0 < a) (hr : 0 < r) (ht : r ≤ t) (hH : 0 < H) (hC : 0 < C)
    (hw : 0 ≤ w) (hW : 0 < W) (hW' : W ≤ exp (C * ε) * w)
    (hs : s ≤ H) (hu : (s ≤ 0 ∧ u = 0) ∨ u = w)
    (hv : V / W ≤ exp (ε * (s - a*t))) :
    V ≤ exp (H * ε) * W ∧
      V ≤ exp (-(a*r*ε)) * W + (H * exp (H+C) * ε) * u := by
  have hb := (div_le_iff₀ hW).mp hv
  constructor
  · refine hb.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hW.le)
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left ((sub_le_self s (mul_nonneg ha.le (hr.le.trans ht))).trans hs) he.le
  rcases hu with ⟨hz,rfl⟩|rfl
  · rw [mul_zero,add_zero]
    refine hb.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hW.le)
    rw [neg_eq_neg_one_mul, mul_comm (-1 : ℝ), mul_assoc, mul_comm (a*r), mul_assoc ε]
    apply mul_le_mul_of_nonneg_left _ he.le
    linarith [mul_le_mul_of_nonneg_left ht ha.le]
  have hh : exp (ε * (s - a*t)) ≤ exp (-(a*r*ε)) + ε * H * exp H := by
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(ε * H))) (exp_pos (ε * H)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h₁
    have h₂ : exp (-(a*r*ε)) ≤ 1 := exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
    have h₃ : exp (ε * H) ≤ exp H := exp_le_exp.mpr (mul_le_of_le_one_left hH.le he')
    calc
      _ ≤ exp (-(a*r*ε)) * exp (ε * H) := by
        rw [← exp_add,exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left (sub_le_sub hs (mul_le_mul_of_nonneg_left ht ha.le)) he.le]
      _ = exp (-(a*r*ε)) + exp (-(a*r*ε)) * (exp (ε * H) - 1) := by ring
      _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have h₄ : 0 ≤ exp (ε * H) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
        exact (mul_le_of_le_one_left h₄ h₂).trans ((show exp (ε*H) - 1 ≤ ε*H*exp (ε*H) by
          linarith only [h₁]).trans (mul_le_mul_of_nonneg_left h₃ (by positivity)))
  refine hb.trans ((mul_le_mul_of_nonneg_right hh hW.le).trans ?_)
  rw [add_mul,exp_add]
  have h₄ := hW'.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_of_le_one_right hC.le he')) hw)
  linarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ ε * H * exp H by positivity)]

end Flows.Anosov.Records
