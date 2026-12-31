import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # CollisionBlocks -/

namespace Flows.Billiards3D.Collision

/-- A single logarithmic delay covers the whole number of blocks
and the final interval needed for propagation of a standard family. -/
theorem blocks {R D : ℝ} {k N : ℕ} (hR : 0 < R) (hD : 1 ≤ D) (hN : 1 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H ε m : ℝ, 1 ≤ H → 0 < ε → ε ≤ 1 → ε ≤ m →
      ∀ n : ℕ, C * (1 + Real.log H + Real.log ε⁻¹) ≤ n →
      ∃ r j : ℕ, R * (1 + Real.log (D * H / (ε * m))) ≤ ((r * N : ℕ) : ℝ) ∧
        k ≤ j ∧ n = r * N + j := by
  have d := Real.log_nonneg hD
  have d₀ : 0 < D := zero_lt_one.trans_le hD
  let A := R * (2 + Real.log D)
  have a : 0 < A := by unfold A; positivity
  refine ⟨1 + ((A + 1) * N + k), le_add_of_nonneg_right (by positivity), ?_⟩
  intro H ε m hH hε hε' hm n hn
  have b := Real.log_nonneg hH
  have hH₀ := zero_lt_one.trans_le hH
  have c := Real.log_nonneg (one_le_inv₀ hε |>.mpr hε')
  let L := 1 + Real.log H + Real.log ε⁻¹
  have hL : 1 ≤ L := by unfold L; linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let r := ⌈A * L⌉₊
  have hr : (r : ℝ) ≤ (A + 1) * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ A * L by positivity)
    unfold r
    linarith
  have len : r * N + k ≤ n := by
    have hm' := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)
    have hk := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) k)
    change (1 + ((A + 1) * N + k)) * L ≤ n at hn
    have : (r : ℝ) * N + k ≤ n := by linarith
    exact_mod_cast this
  refine ⟨r, n - r * N, ?_, by omega, by omega⟩
  have h1 : (r : ℝ) ≤ ((r * N : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right r hN
  refine le_trans ?_ ((Nat.le_ceil (A * L)).trans h1)
  have bound := Real.log_le_log (show 0 < D * H / (ε * m) by have := hε.trans_le hm; positivity)
    (show D * H / (ε * m) ≤ D * H / (ε * ε) from div_le_div_of_nonneg_left
      (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hm hε.le))
  have eq : Real.log (D * H / (ε * ε)) = Real.log D + Real.log H + 2 * Real.log ε⁻¹ := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul d₀.ne' hH₀.ne',
      Real.log_mul hε.ne' hε.ne', Real.log_inv]
    ring
  unfold A
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR.le
  linarith [mul_le_mul_of_nonneg_left hL d, show L = _ from
    (rfl : L = 1 + Real.log H + Real.log ε⁻¹)]

end Flows.Billiards3D.Collision
