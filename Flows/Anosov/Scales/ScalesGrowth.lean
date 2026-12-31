module

public import Flows.Anosov.Scales.ScalesSubrectangle
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # Summing the discounted Jacobian bounds -/

@[expose] public section
open Real Set Finset
noncomputable section
namespace Flows.Anosov.Scales
open Relative

/-- Small growth exponent.
Choose the growth exponent before the length of the list. -/
theorem small_exponent {q : ℝ} (hq : q < 1) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Icc (0:ℝ) δ₀, q * exp (2*δ) < 1 := by
  have h : Continuous (fun x : ℝ => q * exp (2*x)) := by fun_prop
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.continuousAt (isOpen_Iio.mem_nhds (show q * exp (2*0) ∈ Set.Iio (1:ℝ) by simpa using hq)))
  refine ⟨r,hr,fun δ hδ => @hs δ ?_⟩
  simpa [Metric.mem_closedBall,Real.dist_eq,abs_of_nonneg hδ.1] using hδ.2

/-- Sum of discounted Jacobians.
Include the terminal index. -/
theorem sum_bound {q A δ : ℝ} (hq : 0 ≤ q) (hA : 0 ≤ A)
    (he : q * exp (2*δ) < 1) {n : ℕ} {J : ℕ → ℝ}
    (h : ∀ i ≤ n, J i ≤ A * exp (2*δ*i)) :
    ∑ i ∈ range (n+1), q^i * J i ≤ A * (1 / (1 - q * exp (2*δ))) := by
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n+1)
    (mul_nonneg hq (exp_pos (2*δ)).le) he
  rw [pow_zero,Nat.Ico_zero_eq_range] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hA)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  refine (mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (pow_nonneg hq i)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (2*δ) (i:ℝ)]
  ring

/-- Growth for the reversed list.
Compare the Jacobians in the other direction. -/
theorem reversed_growth {A B δ : ℝ} (hB : 0 ≤ B)
    {n : ℕ} {J H : ℕ → ℝ}
    (h : ∀ i ≤ n, J i / J n ≤ A * exp (2*δ*(n-i:ℕ)))
    (hH : ∀ k ≤ n, H k ≤ B * (J (n-k) / J n)) :
    ∀ k ≤ n, H k ≤ B*A * exp (2*δ*k) := by
  intro k hk
  have he := h (n-k) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at he
  exact (hH k hk).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_assoc _ _ _).symm)

/-- Absorption of the finite sum.
Use the geometric series bound in the projected estimate. -/
theorem absorb_growth {q A δ K w X Y T : ℝ} (hq : 0 ≤ q) (hA : 0 ≤ A)
    (he : q * exp (2*δ) < 1) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) {n : ℕ} {J : ℕ → ℝ}
    (h : ∀ i ≤ n, J i ≤ A * exp (2*δ*i))
    (ht : |T| ≤ K*w*X*Y*(1 + ∑ i ∈ range (n+1), q^i * J i)) :
    |T| ≤ (K*(1 + A * (1 / (1 - q * exp (2*δ))))) * w*X*Y := by
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right (sum_bound hq hA he h) 1) (by positivity)).trans_eq ?_)
  ring

end Flows.Anosov.Scales
