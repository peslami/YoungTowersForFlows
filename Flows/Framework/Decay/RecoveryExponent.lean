module

public import Flows.Framework.Decay.LocalWindow

/-! # Joint exponential estimates for the recovery coefficients -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.Recovery
noncomputable section
variable {C c p a r B : ℝ} {k i : ℕ}

/-- Joint rate. Choose the rate small enough to
reserve three quarters of the original decay for other factors. -/
theorem rate (hC : 0 < C) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ c/4 ∧ a*(C+c) ≤ c/2*Real.log 2 := by
  refine ⟨min (c/4) (c/2*Real.log 2/(C+c)),by positivity,min_le_left _ _,?_⟩
  exact (le_div_iff₀ (by positivity : 0 < C+c)).mp (min_le_right _ _)

/-- Two exponential bounds. Use the smaller of
the two exponents after integration. A convex combination gives
decay simultaneously in the recovery scale and the window index. -/
theorem interpolate (hC : 0 < C) (hc : 0 < c) (ha : a*(C+c) ≤ c/2*Real.log 2)
    (p : ℝ) (i : ℕ) :
    min (Real.exp (-c*p)) ((2:ℝ)⁻¹ ^ i * Real.exp (C*p)) ≤
      Real.exp (-(c/2)*p-a*i) := by
  have he : (2:ℝ)⁻¹ ^ i * Real.exp (C*p) =
      Real.exp (C*p-Real.log 2*i) := by
    rw [Real.exp_sub,mul_comm (Real.log 2),Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2),inv_pow,div_eq_mul_inv,mul_comm]
  rw [he]
  by_cases h : -c*p ≤ -(c/2)*p-a*i
  · exact (min_le_left _ _).trans (Real.exp_le_exp.mpr h)
  refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ 2*C+c by positivity)]

/-- Cubic loss.
The number of recovery terms and the quadratic cost of
recentering consume at most one quarter of the scale exponent. -/
theorem cubic (hc : 0 < c) (hk : (k : ℝ)+1 ≤ p) :
    p^2 * ((k : ℝ)+1) ≤ (12/c)^3 * Real.exp (c/4*p) := by
  have hp : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : p ≤ 12/c * Real.exp (c/12*p) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [Real.add_one_le_exp (c/12*p)]
  calc
    _ ≤ p^2*p := mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    _ = p^3 := by ring
    _ ≤ (12/c * Real.exp (c/12*p))^3 := pow_le_pow_left₀ hp he _
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      push_cast
      ring_nf

/-- Absorption of the recentering cost.
The same coefficient works for every scale, level and window. -/
theorem absorb (hC : 0 < C) (hc : 0 < c) (ha : a ≤ c/4)
    (ha' : a*(C+c) ≤ c/2*Real.log 2) (hk : (k : ℝ)+1 ≤ p)
    (h₁ : r ≤ C * Real.exp (-c*p))
    (h₂ : r ≤ ((k : ℝ)+1) * ((2:ℝ)⁻¹ ^ i * (C * Real.exp (C*p)))) :
    p^2 * r ≤ (12/c)^3 * C * Real.exp (-a*(p+i)) := by
  have hp : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : r ≤ ((k : ℝ)+1)*C*Real.exp (-(c/2)*p-a*i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (interpolate hC hc ha' p i) (by positivity))
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (h₁.trans ?_) (h₂.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC.le (by simp)) (by positivity)
  calc
    _ ≤ p^2 * (((k : ℝ)+1)*C*Real.exp (-(c/2)*p-a*i)) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = p^2*((k : ℝ)+1) * (C*Real.exp (-(c/2)*p-a*i)) := by ring
    _ ≤ (12/c)^3 * Real.exp (c/4*p) * (C*Real.exp (-(c/2)*p-a*i)) :=
      mul_le_mul_of_nonneg_right (cubic hc hk) (by positivity)
    _ = (12/c)^3 * C * Real.exp (c/4*p + (-(c/2)*p-a*i)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      linarith [mul_le_mul_of_nonneg_right ha hp]

end
end Flows.Framework.Recovery
