module

public import Flows.Framework.Cancellation.AverageChoices

/-! # Uniform bounds over the relevant increments -/

@[expose] public section
open Filter Set
open scoped Topology
namespace Flows.Framework.YoungStructure.Realization
noncomputable section

/-- Longer increment in the unit interval.
For fixed length `N`, the upper endpoint of the window tends to
zero fast enough to bound all longer increments `N*t` at once. -/
theorem average_window {β : ℝ} (hβ' : β < 1/4) (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (r^(1+β/2)) (r^(1-β/2)), N*t ≤ 1 := by
  filter_upwards [power_gap N (show 0 < 1-β/2 by linarith)] with r hr
  rw [Real.rpow_zero,mul_one] at hr
  intro t ht
  exact (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg N)).trans
    (hr.le.trans (by norm_num))

/-- Uncovered contribution after averaging.
Allow for the length `N` in the tolerance for the uncovered cost `U`. -/
theorem uncovered_quarter {N : ℕ} {U ξ M₀ : ℝ} (hN : 0 < N)
    (hu : U ≤ ξ/4/(N:ℝ)*M₀) : N*U ≤ ξ/4*M₀ := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq
    (by rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'])

end
end Flows.Framework.YoungStructure.Realization
