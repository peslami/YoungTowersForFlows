module

public import Flows.Framework.Recovery.RecoveryIndex

/-! # Choice of the initial depth and central height radius -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}

/-- Recovery parameters.
First fix the initial return multiplier and then the radius
multiplier. Both are independent of the scale and shell. -/
structure Parameters (C c A B : ℝ) : Prop where
  constant : 0 < C
  rate : 0 < c
  initial : 0 < A
  radius : 0 < B
  depth : C+c ≤ c/2*A
  shell : C+c ≤ c*B

/-- Admissible multipliers.
The hypotheses impose only lower bounds on the multipliers. -/
theorem parameters (hC : 0 < C) (hc : 0 < c) : ∃ A B, Parameters C c A B :=
  ⟨(C+c)/(c/2),(C+c)/c,hC,hc,by positivity,by positivity,
    (mul_div_cancel₀ _ (by positivity : c/2 ≠ 0)).symm.le,
    (mul_div_cancel₀ _ hc.ne').symm.le⟩

/-- Scale absorbed by the initial return count.
This applies to the initial mean and every later difference. -/
theorem Parameters.initial_bound (h : Parameters C c A B) (hq : 1 ≤ q) (j : ℕ) :
    C*q+c*q ≤ c/2*((⌈A*q⌉₊ : ℝ)+j) := by
  have hc := h.rate
  have hp : 0 ≤ q := by linarith
  linarith [mul_le_mul_of_nonneg_right h.depth hp,
    mul_le_mul_of_nonneg_left (Nat.le_ceil (A*q)) hc.le,
    mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) j)]

/-- Support in terms of depth.
The reserved term has an interval of radius proportional to
the initial scale. At all other labels the depth controls both
the return count and the shell index. -/
theorem Parameters.support (h : Parameters C c A B) (hq : 1 ≤ q) (p : ℕ × ℕ) :
    B*((⌈A*q⌉₊ : ℝ)+p.1)+p.2+1 ≤
      (B*(A+1)+2)*(q+(place ⌈A*q⌉₊ p).1) := by
  have hB := h.radius
  have hA := h.initial
  have hp : 0 < q := by linarith
  have hl := Nat.ceil_lt_add_one (show 0 ≤ A*q by positivity)
  by_cases he : p = (0,0)
  · subst p
    simp only [place,ite_true,Nat.cast_zero,add_zero]
    linarith [mul_lt_mul_of_pos_left hl hB,mul_le_mul_of_nonneg_left hq hB.le]
  simp only [place,ite_eq_right he,Nat.cast_add]
  have h₁ := Nat.cast_nonneg (α := ℝ) p.1
  have h₂ := Nat.cast_nonneg (α := ℝ) p.2
  have h₃ := Nat.cast_nonneg (α := ℝ) ⌈A*q⌉₊
  have ht : 0 ≤ B*A*(q+((⌈A*q⌉₊ : ℝ)+p.1+p.2)) := by positivity
  linarith [mul_nonneg hB.le hp.le,mul_nonneg hB.le h₂]

end
end Flows.Framework.Recovery
