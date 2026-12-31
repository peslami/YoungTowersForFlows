import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Scale choice in Lemma 20.6(i) -/

open Real Set
noncomputable section
namespace Flows.Billiards3D.Visits

/-- The cutoff scale of the exceptional cylinder. -/
def radius (β : ℝ) (l : ℕ) := 3*exp (-β*l)

/-- The delay grows at most linearly in the scale index. -/
theorem delay {β C K : ℝ} (hb : 0 < β) (hc : 1 ≤ C) (hk : 1 ≤ K) :
    ∃ A k : ℕ, 5 ≤ A ∧ ∀ l : ℕ, k < l →
      radius β l ∈ Ioo (0:ℝ) 1 ∧
      C * (1 + log (K / radius β l) + log (radius β l)⁻¹) ≤ (A*l : ℕ) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (C*(1 + log K + 2*β))
  obtain ⟨k,ht⟩ := exists_nat_gt (log 3 / β)
  refine ⟨max A 5,k,le_max_right _ _,?_⟩
  intro l hl
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast Nat.zero_lt_of_lt hl
  have hr : 0 < radius β l := mul_pos (by norm_num) (exp_pos _)
  have he : log (radius β l) = log 3 - β*l := by
    rw [radius,log_mul (by norm_num) (exp_pos _).ne',log_exp,neg_mul,sub_eq_add_neg]
  have hh := (div_lt_iff₀ hb).mp (ht.trans (by exact_mod_cast hl : (k:ℝ) < l))
  refine ⟨⟨hr,(log_neg_iff hr).mp ?_⟩,?_⟩
  · rw [he]
    linarith
  rw [log_div (zero_lt_one.trans_le hk).ne' hr.ne',log_inv,he,Nat.cast_mul]
  have ha : C * (1 + log K + 2*β) ≤ ((max A 5 : ℕ):ℝ) :=
    hA.le.trans (by exact_mod_cast (le_max_left A 5))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg l))
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc)
  have hp := mul_le_mul_of_nonneg_left hl' (add_nonneg zero_le_one (log_nonneg hk))
  linarith only [hp,log_nonneg (show (1:ℝ) ≤ 3 by norm_num)]

end Flows.Billiards3D.Visits
