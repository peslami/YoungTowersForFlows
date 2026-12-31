module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Choosing the exponent and the time of the graph transform -/

@[expose] public section
noncomputable section
open Filter Real
namespace Flows.Anosov.Charts
variable {a b c η : ℝ}

/-- Choice of exponent.
Reserve a positive expansion rate after allowing for the inverse map. -/
theorem exponent (ha : 0 < a) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η * b < a := by
  refine ⟨min (1/2) (a/b/2),lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  exact (lt_div_iff₀ hb).mp ((min_le_right _ _).trans_lt
    (half_lt_self (div_pos ha hb)))

/-- Exponential growth.
Absorb a fixed constant at sufficiently large times. -/
theorem growth (ha : 0 < a) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, 4*C < c * exp (a*t) :=
  ((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop hc).eventually
    (eventually_gt_atTop _)

/-- Simultaneous normal estimates.
Choose one time threshold for all admissible normal factors. -/
theorem rates (ha : 0 < a) (hc : 0 < c) (he : 0 < η) (h : η * b < a) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ u s : ℝ,
      c * exp (a*t) ≤ u → c * exp (-b*t) ≤ s →
      C/u < 1/4 ∧ C/(u * s ^ η) < 1/4 := by
  have h₀ : 0 < c * c ^ η := by positivity
  filter_upwards [growth ha hc C,growth (sub_pos.mpr h) h₀ C] with t h₁ h₂
  intro u s hu hs
  have hu₀ : 0 < u := (mul_pos hc (exp_pos _)).trans_le hu
  have hs₀ : 0 < s := (mul_pos hc (exp_pos _)).trans_le hs
  refine ⟨(div_lt_iff₀ hu₀).mpr (by linarith), (div_lt_iff₀ (show 0 < u*s^η by positivity)).mpr ?_⟩
  have h₃ := mul_le_mul hu (rpow_le_rpow (mul_pos hc (exp_pos _)).le hs he.le)
    (by positivity) hu₀.le
  rw [mul_rpow hc.le (exp_pos _).le,← exp_mul,
    mul_mul_mul_comm,← exp_add,show a*t + -b*t*η = (a-η*b)*t by ring] at h₃
  linarith

/-- Contraction of both derivative coefficients.
Combine the slope bound with the inverse differential.
The Hölder estimate uses one extra fractional power of its norm. -/
theorem contraction (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η*b < a ∧
    ∀ C : ℝ, 0 < C → ∀ᶠ t : ℝ in atTop, 0 < t ∧ ∀ u s Λ₁ Λ₂ : ℝ,
      c * exp (a*t) ≤ u → c * exp (-b*t) ≤ s →
      0 ≤ Λ₁ → 0 ≤ Λ₂ → Λ₁ ≤ C * s / u → Λ₂ ≤ C / s →
      Λ₁ * Λ₂ < 1/4 ∧ Λ₁ * Λ₂ * Λ₂^η < 1/4 := by
  obtain ⟨η,he,he',h⟩ := exponent ha hb
  refine ⟨η,he,he',h,fun C hC => ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),rates ha hc he h (C*C),
    rates ha hc he h (C*C*C^η)] with t ht h₁ h₂
  refine ⟨ht,?_⟩
  intro u s L D hu hs hL hD hL' hD'
  have hu₀ : 0 < u := (mul_pos hc (exp_pos _)).trans_le hu
  have hs₀ : 0 < s := (mul_pos hc (exp_pos _)).trans_le hs
  have h₃ : L * D ≤ C*C/u := by
    calc
      _ ≤ C*s/u * (C/s) := mul_le_mul hL' hD' hD (by positivity)
      _ = C*C/u := by field_simp
  refine ⟨h₃.trans_lt (h₁ u s hu hs).1,?_⟩
  calc
    _ ≤ C*C/u * (C/s)^η :=
      mul_le_mul h₃ (rpow_le_rpow hD hD' he.le) (by positivity) (by positivity)
    _ = C*C*C^η/(u * s^η) := by rw [div_rpow hC.le hs₀.le,div_mul_div_comm]
    _ < 1/4 := (h₂ u s hu hs).2

end Flows.Anosov.Charts
