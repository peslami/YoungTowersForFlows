module

public import Flows.Anosov.Sections.SectionSelectArc
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform number of time windows -/

@[expose] public section
open Real Set Filter
noncomputable section
namespace Flows.Anosov.Flow

/-- Uniform choice of the number of time windows.
Choose the expansion time before the spatial scale. One extra
window includes the right endpoint of the elapsed time interval. -/
theorem window_count {h c δ C K : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hd : 0 < δ) (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ n : ℕ, 0 < n ∧ ∀ r : ℝ, 0 < r →
      (↑(n+1 : ℕ) : ℝ) * (2*(δ*r)+C*r) + δ*r ≤ K * exp (c*(n*h)) * (δ*r) := by
  have hl := (tendsto_exp_div_pow_atTop 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hc hh))
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop (1:ℕ)).and (hl.eventually
    (eventually_ge_atTop ((5*δ+2*C) / (K*δ*(c*h)))))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := one_pos.trans_le hn'
  change _ ≤ exp (c*h*n) / (c*h*n)^1 at he
  rw [pow_one,div_le_div_iff₀ (by positivity) (by positivity)] at he
  have hx : (5*δ+2*C) * n ≤ K * exp (c*(n*h)) * δ := by
    apply le_of_mul_le_mul_right _ (mul_pos hc hh)
    rw [show c*((n:ℝ)*h) = c*h*n by ring]
    linarith only [he]
  refine ⟨n,hn,?_⟩
  intro r hr
  rw [Nat.cast_add,Nat.cast_one]
  have ht := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 3*δ+ C by positivity)
  have ht' : ((n:ℝ)+1) * (2*δ+C) + δ ≤ K * exp (c*(n*h)) * δ := by
    linarith only [ht,hx]
  linarith only [mul_le_mul_of_nonneg_right ht' hr.le]

end Flows.Anosov.Flow
