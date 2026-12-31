module

public import Flows.Anosov.Geometry.HeightsIterate

/-! # Balancing expansion and contraction -/

@[expose] public section
open Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {c L d : ℝ}

/-- Choice of an integer time.
Balance the growing and decaying terms at a logarithmic scale. -/
theorem balance (hc : 0 < c) (hL : 0 < L) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ n : ℕ, exp (L*n) * d ≤ d ^ (c/(c+L)) ∧
      exp (-c*n) ≤ exp c * d ^ (c/(c+L)) := by
  let z := -log d/(c+L)
  have h : 0 ≤ z := div_nonneg (neg_nonneg.mpr (log_nonpos hd.le hd')) (by positivity)
  have hs : (c+L)*z = -log d := by unfold z; field_simp
  refine ⟨⌊z⌋₊,?_,?_⟩
  · rw [← exp_log hd,← exp_add,← exp_mul,exp_le_exp]
    have he : log d * (c/(c+L)) = -c*z := by unfold z; ring
    rw [he]
    linarith only [hs,mul_le_mul_of_nonneg_left (Nat.floor_le h) hL.le]
  rw [rpow_def_of_pos hd,← exp_add,exp_le_exp]
  have he : log d * (c/(c+L)) = -c*z := by unfold z; ring
  rw [he]
  linarith only [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one z) hc]

/-- Resulting power estimate.
Insert the chosen time and handle zero separation by passage to the limit. -/
theorem comparison {r a C K : ℝ} (hc : 0 < c) (hL : 0 < L) (hr : 0 < r)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : ∀ n : ℕ, r * a ≤ 2*C * (exp (L*n)*d) + 2*K * exp (-c*n)) :
    a ≤ ((2*C+2*K*exp c)/r) * d ^ (c/(c+L)) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    have ht : Tendsto (fun n : ℕ => 2*C * (exp (L*n)*0) + 2*K * exp (-c*n)) atTop (𝓝 0) := by
      have hu := tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
      simpa [Function.comp_def] using hu.const_mul (2*K)
    have hu := ge_of_tendsto ht (Eventually.of_forall h)
    rw [zero_rpow (by positivity : c/(c+L) ≠ 0),mul_zero]
    exact nonpos_of_mul_nonpos_right hu hr
  obtain ⟨n,hn,h₁⟩ := balance hc hL hd hd'
  rw [div_mul_eq_mul_div,le_div_iff₀' hr]
  exact (h n).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hn (by positivity))
    (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq (by ring))

end Flows.Anosov.Flow.Heights
