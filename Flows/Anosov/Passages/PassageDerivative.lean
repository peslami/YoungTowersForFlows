module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Derivative products on iterated intervals -/

@[expose] public section
open Set Real Finset
noncomputable section
namespace Flows.Anosov.Passage

/-- Composed coordinate.
Apply scalar changes in their itinerary order. -/
def coord (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => f n ∘ coord f n

/-- Regularity along the interval.
Record the uniform lower bound and Hölder control of the derivatives. -/
structure Regular (f : ℕ → ℝ → ℝ) (I : Set ℝ) (n : ℕ) (m H η : ℝ) : Prop where
  positive : 0 < m
  bound : 0 ≤ H
  exponent : 0 < η
  diff : ∀ j < n, ∀ x ∈ I, DifferentiableAt ℝ (f j) (coord f j x)
  lower : ∀ j < n, ∀ x ∈ I, m ≤ |deriv (f j) (coord f j x)|
  variation : ∀ j < n, ∀ x ∈ I, ∀ y ∈ I,
    |deriv (f j) (coord f j x) - deriv (f j) (coord f j y)| ≤
      H * dist (coord f j x) (coord f j y) ^ η

variable {f : ℕ → ℝ → ℝ} {I : Set ℝ} {n i j : ℕ} {m H η x y : ℝ}

/-- Logarithmic bound.
Compare the absolute derivatives above the positive lower bound. -/
theorem log_bound (hm : 0 < m) (hx : m ≤ |x|) (hy : m ≤ |y|) :
    |log |x| - log (|y|)| ≤ m⁻¹ * |x-y| := by
  have aux {a b : ℝ} (ha : m ≤ |a|) (hb : m ≤ |b|) :
      log |a| - log |b| ≤ m⁻¹ * |a-b| := by
    have h₁ := hm.trans_le ha
    have h₂ := hm.trans_le hb
    rw [← log_div h₁.ne' h₂.ne',← div_eq_inv_mul]
    refine (log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
    rw [← div_self h₂.ne',← sub_div]
    exact div_le_div₀ (abs_nonneg _) (abs_sub_abs_le_abs_sub _ _) hm hb
  apply abs_le.mpr
  exact ⟨by have hh := aux hy hx; rw [abs_sub_comm y x] at hh; linarith,aux hx hy⟩

/-- Derivative formula.
Apply the chain rule at each iterate and sum the logarithmic derivatives. -/
theorem Regular.derivative (h : Regular f I n m H η) (hi : i ≤ n) (hx : x ∈ I) :
    DifferentiableAt ℝ (coord f i) x ∧ deriv (coord f i) x ≠ 0 ∧
      log |deriv (coord f i) x| = ∑ j ∈ range i, log |deriv (f j) (coord f j x)| := by
  induction i with
  | zero => simp [coord]
  | succ i ih =>
    obtain ⟨hd,hn,he⟩ := ih (Nat.le_of_succ_le hi)
    have hf := h.diff i hi x hx
    have hg := h.positive.trans_le (h.lower i hi x hx)
    have hh := abs_pos.mp hg
    rw [coord,deriv_comp x hf hd]
    refine ⟨DifferentiableAt.comp x hf hd,mul_ne_zero hh hn,?_⟩
    rw [abs_mul,log_mul hg.ne' (abs_pos.mpr hn).ne',he,sum_range_succ,add_comm]

end Flows.Anosov.Passage
