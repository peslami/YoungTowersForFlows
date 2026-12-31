module

public import Flows.Anosov.Records.RecordsMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-! # The ratio of record scales -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

variable {w W d L κ C : ℝ}

/-- Power of the ratio.
Charge the scale loss to the elapsed number of blocks. -/
theorem ratio_upper (hW : 0 < W) (hd : 0 < d) (hL : 0 < L) (hk : 0 ≤ κ)
    (j : ℕ) (hw : L*exp (-(C*j))*W ≤ w) :
    (d/w)^κ ≤ ((L⁻¹)^κ * (d/W)^κ) * exp (C*κ*j) := by
  have hs : 0 < L*exp (-(C*j))*W := by positivity
  have he : d/(L*exp (-(C*j))*W) = L⁻¹*(d/W)*exp (C*j) := by
    rw [exp_neg]
    field_simp
  refine (Real.rpow_le_rpow (div_nonneg hd.le (hs.trans_le hw).le)
    (div_le_div_of_nonneg_left hd.le hs hw) hk).trans_eq ?_
  rw [he,Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity)
    (by positivity),← Real.exp_mul,show C*j*κ = C*κ*j by ring]

/-- Choice of exponent.
Stay below the rate in the waiting estimate. -/
theorem small_power {c : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ κ > 0, C*κ < c := by
  refine ⟨c/2/C,by positivity,?_⟩
  rw [mul_div_cancel₀ _ hC.ne']
  exact half_lt_self hc

end Flows.Anosov.Records
