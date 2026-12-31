module

public import Flows.Framework.Cancellation.BlockBracket

/-! # The final return in a block of discounted widths -/

@[expose] public section
namespace Flows.Framework
noncomputable section
variable {θ F q C c : ℝ} {A : ℕ → ℝ} {k N : ℕ}

/-- Last term of the width envelope.
The current width enters without a discount. Every earlier width
acquires one more factor of the discount `θ`. -/
theorem widthEnvelope_succ_le (hθ : 0 ≤ θ) (A : ℕ → ℝ) (k : ℕ) :
    widthEnvelope θ A (k+1) ≤ max (A (k+1)) (θ * widthEnvelope θ A k) := by
  apply Finset.sup'_le
  intro j hj
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rcases hu.eq_or_lt with rfl | h
  · simp
  have hl : j ≤ k := Nat.le_of_lt_succ h
  rw [show k+1-j = (k-j)+1 by omega,pow_succ',mul_assoc]
  exact (mul_le_mul_of_nonneg_left (widthEnvelope_ge θ A hl) hθ).trans (le_max_right _ _)

namespace YoungStructure.Realization

/-- Contraction at the last return.
Compare the new width with the envelope at the start of the block.
The preceding envelope carries the additional discount `θ`. -/
theorem envelope_last_step (hθ : 0 < θ) (hA : 0 ≤ A k) (hN : 0 < N)
    (hlast : A (k+N) ≤ q * widthEnvelope θ A k)
    (hprev : widthEnvelope θ A (k+(N-1)) ≤ F * widthEnvelope θ A k) :
    widthEnvelope θ A (k+N) ≤ max q (θ*F) * widthEnvelope θ A k := by
  have hp := hA.trans (widthEnvelope_self θ A k)
  have hu := widthEnvelope_succ_le hθ.le A (k+(N-1))
  rw [show k+(N-1)+1 = k+N by omega] at hu
  rw [max_mul_of_nonneg _ _ hp,mul_assoc]
  exact hu.trans (max_le_max hlast (mul_le_mul_of_nonneg_left hprev hθ.le))

/-- Strict contraction factor.
The maximum is positive through the discounted growth factor
`θ*F`. Both entries in the maximum are less than one. -/
theorem envelope_factor (hθ : 0 < θ) (hF : 1 ≤ F) (hq : q < 1) (hθF : θ*F < 1) :
    0 < max q (θ*F) ∧ max q (θ*F) < 1 :=
  ⟨(mul_pos hθ (zero_lt_one.trans_le hF)).trans_le (le_max_right _ _),max_lt hq hθF⟩

/-- Tolerances for the visit estimate.
Reserve half the allowed error for the squared norm on the
distinguished set and the other half for the loss of norm. -/
theorem visit_tolerance (hC : 0 < C) (hc : 0 < c) :
    ∃ ξ d : ℝ, 0 < ξ ∧ 0 < d ∧ ∀ δ : ℝ, δ ≤ d → C*(ξ^2 + 5*δ) ≤ c/4 := by
  refine ⟨Real.sqrt (c/(8*C)),c/(40*C),by positivity,by positivity,?_⟩
  intro δ hδ
  rw [Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 5))) hC.le).trans_eq ?_
  field_simp
  ring

end YoungStructure.Realization
end
end Flows.Framework
