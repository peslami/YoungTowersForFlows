module

public import Flows.Framework.Mixing.DelayedDecay

/-! # Choice of scale in the landing estimate -/

@[expose] public section
namespace Flows.Framework.LandingScale
variable {C A a q t κ s : ℝ}

/-- Scale exponent. The two upper bounds
control the threshold time and the delay error respectively. -/
noncomputable def slope (C A q : ℝ) := min (1/(2*C)) (q/(4*A))

/-- Admissible slope. Both restrictions hold for
one positive slope. -/
theorem admissible (hc : 0 < C) (ha : 0 < A) (hq : 0 < q) :
    0 < slope C A q ∧ 2*C*slope C A q ≤ 1 ∧ 4*A*slope C A q ≤ q := by
  unfold slope
  exact ⟨lt_min (by positivity) (by positivity),
    (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp (min_le_left _ _)),
    (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))⟩

/-- Threshold. The exponential scale is available
at every time at least twice the landing constant. -/
theorem threshold (hk : 0 < κ) (ht : 0 ≤ t) (hκ : 2*C*κ ≤ 1) (hc : 2*C ≤ t) :
    Real.exp (-κ*t) ≤ 1 ∧ C * Real.log (1 / Real.exp (-κ*t)) + C ≤ t := by
  refine ⟨Real.exp_le_one_iff.mpr (by nlinarith),?_⟩
  rw [one_div,Real.log_inv,Real.log_exp]
  nlinarith only [hc,mul_le_mul_of_nonneg_right hκ ht]

/-- Balanced powers. Both errors have at least
the smaller of the two indicated exponential rates. -/
theorem powers (ht : 0 ≤ t) (hκ : 4*A*κ ≤ q) (hs : s ≤ κ*a) (hs' : s ≤ q/2) :
    Real.exp (-κ*t) ^ a ≤ Real.exp (-s*t) ∧
    (Real.exp (-κ*t) ^ (-A))^2 * Real.exp (-q*t) ≤ Real.exp (-s*t) := by
  simp only [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,sq,← Real.exp_add]
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hs ht])
  · exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hκ ht, mul_le_mul_of_nonneg_right hs' ht])

end Flows.Framework.LandingScale
