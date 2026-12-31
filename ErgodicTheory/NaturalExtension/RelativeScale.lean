module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The relative scale in Proposition 4.2

For a common prefix of length n, compare the scale with the square root
of the geometric contraction. This gives one exponent for all scales and
all finite endpoint factors. -/

@[expose] public section
namespace Flows.Framework

/-- Power of a power. This changes the order of the
natural and real exponents in the symbolic distance. -/
theorem pow_rpow_swap {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (u : ℝ) :
    (a ^ n) ^ u = (a ^ u) ^ n := by
  rw [← Real.rpow_natCast_mul ha, mul_comm (n : ℝ), Real.rpow_mul_natCast ha]

/-- Symbolic exponent. One exponent controls the three
decaying factors in the relative estimate. -/
theorem symbolic_exponent {a b p : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hab : 0 ≤ b) (hb : b < 1) (hp : 0 < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ,
      a ^ n ≤ ((1 / 2 : ℝ) ^ n) ^ η ∧ b ^ n ≤ ((1 / 2 : ℝ) ^ n) ^ η ∧
      (a ^ n) ^ p ≤ ((1 / 2 : ℝ) ^ n) ^ η := by
  let θ := max a (max |b| (a ^ p))
  have hθ : 0 < θ := ha.trans_le (le_max_left _ _)
  have hθ' : θ < 1 := max_lt ha' (max_lt (by rwa [abs_of_nonneg hab])
    (Real.rpow_lt_one ha.le ha' hp))
  refine ⟨Real.logb (1 / 2) θ, Real.logb_pos_of_base_lt_one (by norm_num)
    (by norm_num) hθ hθ', fun n => ?_⟩
  rw [pow_rpow_swap (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.rpow_logb (by norm_num) (by norm_num) hθ, pow_rpow_swap ha.le]
  exact ⟨pow_le_pow_left₀ ha.le (le_max_left _ _) _,
    pow_le_pow_left₀ hab ((le_abs_self b).trans ((le_max_left _ _).trans (le_max_right _ _))) _,
    pow_le_pow_left₀ (Real.rpow_pos_of_pos ha p).le
      ((le_max_right _ _).trans (le_max_right _ _)) _⟩

/-- Relative bound. The first estimate comes from future
regularity. The second comes from iterating the strip inequality. -/
theorem relative_bound {a b p A B E : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb₀ : 0 ≤ b) (hb : b < 1) (hp : 0 < p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (r L u : ℝ), 0 < r → 1 ≤ L →
      u ≤ A * (a ^ n)^2 → u ≤ B * b ^ n * r * L + E * r ^ (1 + p) →
      u ≤ (A + B + E) * r * L * ((1 / 2 : ℝ)^n) ^ η := by
  obtain ⟨η,hη,h⟩ := symbolic_exponent ha ha' hb₀ hb hp
  refine ⟨η,hη,fun n r L u hr hL h₁ h₂ => ?_⟩
  obtain ⟨hna,hnb,hnp⟩ := h n
  let d := ((1 / 2 : ℝ)^n) ^ η
  have hd : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hL' := zero_le_one.trans hL
  rcases le_total (a^n) r with hl | hs
  · calc
      u ≤ A * (a ^ n)^2 := h₁
      _ = A * (a ^ n) * 1 * (a ^ n) := by ring
      _ ≤ (A + B + E) * r * L * d :=
        mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hl (by positivity)
          (by positivity)) hL zero_le_one (by positivity)) hna (by positivity) (by positivity)
  · have he : r ^ p ≤ d := (Real.rpow_le_rpow hr.le hs hp.le).trans hnp
    rw [Real.rpow_add hr, Real.rpow_one] at h₂
    calc
      u ≤ B * b ^ n * r * L + E * (r * r ^ p) := h₂
      _ ≤ B * d * r * L + E * (r * d) := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnb hB) hr.le) hL')
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr.le) hE)
      _ = B * r * L * d + E * r * 1 * d := by ring
      _ ≤ B * r * L * d + E * r * L * d := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hd)
      _ = (B + E) * r * L * d := by ring
      _ ≤ (A + B + E) * r * L * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hr.le) hL') hd

end Flows.Framework
