module

public import Flows.Framework.Cancellation.BlockDecay

/-! # A strict bound for the coefficient in the visit estimate -/

@[expose] public section
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {C c ε B : ℝ} {start N : ℕ}

/-- Linear upper bound for a decreasing exponential.
Invert the tangent bound for the exponential on the interval
`0 ≤ x ≤ 1/3` to retain three quarters of the linear decrease. -/
theorem block_bracket_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    Real.exp (-x) ≤ 1 - 3*x/4 := by
  rw [Real.exp_neg,inv_eq_one_div]
  refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp x)).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < x+1)]
  nlinarith [mul_le_mul_of_nonneg_left hx' hx]

/-- Length for the initial visits.
Choose the block length `N` so that a quarter of the linear decrease
pays for the constant term and the first `start` visits. -/
theorem block_bracket_length (C : ℝ) (hc : 0 < c) (start : ℕ) :
    ∃ N : ℕ, start < N ∧ 3*C + 8*C*start ≤ c*N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (start : ℝ) ((3*C + 8*C*start)/c))
  obtain ⟨hs,hu⟩ := max_lt_iff.mp hN
  exact ⟨N,Nat.cast_lt.mp hs,by rw [mul_comm c]; exact ((div_lt_iff₀ hc).mp hu).le⟩

/-- Range of the visit parameter.
A single upper bound for the parameter `ε` keeps the exponential
argument in the range of the linear estimate. -/
theorem block_bracket_range (hC : 0 < C) (hc : 0 < c) (hN : 0 < N)
    (hs : 3*C + 8*C*start ≤ c*N) (he : 0 < ε) (he' : ε ≤ 1/(3*c*N)) :
    0 ≤ ε*(c*N-C) ∧ ε*(c*N-C) ≤ 1/3 ∧
      0 < 1-c*ε*N/4 ∧ 1-c*ε*N/4 < 1 := by
  have hu := (le_div_iff₀ (by positivity : 0 < 3*c*N)).mp he'
  have hp : 0 ≤ c*N-C := by linarith [show 0 ≤ 8*C*start by positivity]
  refine ⟨mul_nonneg he.le hp,?_,?_,?_⟩
  · linarith [mul_pos he hC]
  · linarith
  · linarith [show 0 < c*ε*N by positivity]

/-- Total contribution of the visits.
The initial visits cost at most one quarter of the linear decrease
after reserving the constant term. The remaining visits cost at most
one more quarter under the bound on the error `B`. -/
theorem block_bracket_error (hs : 3*C + 8*C*start ≤ c*N) (he : 0 < ε) (hb : C*B ≤ c/4) :
    C*ε*(2*start+N*B) ≤ c*ε*N/2 - 3*ε*C/4 := by
  linarith only [mul_le_mul_of_nonneg_left hs he.le,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ ε*N by positivity)]

/-- Sum of the two costs.
After adding the visit contribution to the exponential term,
one quarter of the linear decrease remains. -/
theorem block_bracket_bound (hs : 3*C + 8*C*start ≤ c*N) (he : 0 < ε) (hb : C*B ≤ c/4)
    (hx : 0 ≤ ε*(c*N-C)) (hx' : ε*(c*N-C) ≤ 1/3) :
    Real.exp (ε*(C-c*N)) + C*ε*(2*start+N*B) ≤ 1-c*ε*N/4 := by
  rw [show ε*(C-c*N) = -(ε*(c*N-C)) by ring]
  linarith only [block_bracket_exp hx hx',block_bracket_error hs he hb]

/-- Uniform contraction coefficient.
Choose the length `N` first. For every sufficiently small positive
visit parameter `ε`, the same strict bound holds for all errors
`B` satisfying the stated comparison. -/
theorem block_bracket (hC : 0 < C) (hc : 0 < c) (start : ℕ) :
    ∃ N : ℕ, start < N ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      0 < 1-c*ε*N/4 ∧ 1-c*ε*N/4 < 1 ∧
      ∀ B : ℝ, C*B ≤ c/4 →
        Real.exp (ε*(C-c*N)) + C*ε*(2*start+N*B) ≤ 1-c*ε*N/4 := by
  obtain ⟨N,hN,hs⟩ := block_bracket_length C hc start
  have hn : 0 < N := (Nat.zero_le start).trans_lt hN
  refine ⟨N,hN,1/(3*c*N),by positivity,?_⟩
  intro ε he he'
  obtain ⟨hx,hx',hl,hu⟩ := block_bracket_range hC hc hn hs he he'
  exact ⟨hl,hu,fun _ hb => block_bracket_bound hs he hb hx hx'⟩

end
end Flows.Framework.YoungStructure.Realization
