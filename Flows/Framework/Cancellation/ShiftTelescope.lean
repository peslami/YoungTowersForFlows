module

public import Flows.Framework.Cancellation.RectangleCost

/-! # Repeated translations by a rectangle displacement -/

@[expose] public section
open MeasureTheory
namespace Flows.Framework
noncomputable section
variable {f : ℝ → ℝ} {K t d c a ρ : ℝ}

/-- Change of starting height.
Translation invariance of Lebesgue measure removes the initial shift
`v` from the norm of the difference at increment `b`. -/
theorem shiftEnergy_sqrt_lp (hm : Measurable f) (b v : ℝ) :
    Real.sqrt (shiftEnergy f b) =
      lpNorm (fun s => f (s+v) - f (s+v+b)) 2 volume := by
  have he : Measurable (fun s => f (s+v) - f (s+v+b)) := by fun_prop
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    he.aestronglyMeasurable,shiftEnergy,Real.sqrt_eq_rpow,
    ← integral_add_right_eq_self (fun s => (f s - f (s+b))^2) v]
  simp [Real.norm_eq_abs,sq_abs]

/-- Triangle inequality for two increments.
Insert the intermediate height `s+u` before translating by `v`. -/
theorem shiftEnergy_sqrt_add (hf : HeightBound f K) (hm : Measurable f) (u v : ℝ) :
    Real.sqrt (shiftEnergy f (u+v)) ≤
      Real.sqrt (shiftEnergy f u) + Real.sqrt (shiftEnergy f v) := by
  rw [shiftEnergy_sqrt_lp hm (u+v) 0,shiftEnergy_sqrt_lp hm u 0,shiftEnergy_sqrt_lp hm v u]
  simp only [add_zero]
  have he : (fun s => f s - f (s+(u+v))) =
      (fun s => f s - f (s+u)) + (fun s => f (s+u) - f (s+u+v)) := by
    funext s
    simp only [Pi.add_apply,add_assoc,sub_add_sub_cancel]
  have hu : Measurable (fun s => f s - f (s+u)) := by fun_prop
  rw [he]
  exact lpNorm_add_le ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
    (hf.energy hm u).2.1) (by norm_num)

/-- Repeated increments.
Each step adds at most the norm of one difference. -/
theorem shiftEnergy_sqrt_nat_mul (hf : HeightBound f K) (hm : Measurable f)
    (n : ℕ) (d : ℝ) :
    Real.sqrt (shiftEnergy f (n*d)) ≤ (n : ℝ) * Real.sqrt (shiftEnergy f d) := by
  induction n with
  | zero => simp [shiftEnergy]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact (shiftEnergy_sqrt_add hf hm _ _).trans (add_le_add ih le_rfl)

/-- Energy of repeated increments.
Square the norm estimate after all `n` steps. -/
theorem shiftEnergy_nat_mul (hf : HeightBound f K) (hm : Measurable f)
    (n : ℕ) (d : ℝ) :
    shiftEnergy f (n*d) ≤ (n : ℝ)^2 * shiftEnergy f d := by
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (shiftEnergy_sqrt_nat_mul hf hm n d) 2
  rwa [mul_pow,Real.sq_sqrt (shiftEnergy_nonneg _ _),Real.sq_sqrt (shiftEnergy_nonneg _ _)] at he

/-- Orientation of the displacement.
The energy of a step of length `|d|` equals that of the signed displacement `d`. -/
theorem shiftEnergy_abs (f : ℝ → ℝ) (d : ℝ) : shiftEnergy f |d| = shiftEnergy f d := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,shiftEnergy_neg]

/-- Remainder after full steps.
The remaining increment lies between zero and one step length. -/
theorem shift_remainder_le (ht : 0 ≤ t) (hd : 0 < |d|) :
    |t - (⌊t / |d|⌋₊ : ℝ) * (|d|)| ≤ |d| := by
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t / |d|))
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

/-- Number of full steps.
The lower bound for the displacement at scale `ρ` bounds the
number of steps uniformly in the target increment `t`. -/
theorem shift_steps_le (ht : 0 ≤ t) (hc : 0 < c) (ha : 0 < a)
    (hs : a*t/2 ≤ ρ) (hρ : 0 < ρ) (hd : c*ρ ≤ |d|) :
    (⌊t / |d|⌋₊ : ℝ) ≤ 2 / (c*a) := by
  have hp := (mul_pos hc hρ).trans_le hd
  refine (Nat.floor_le (div_nonneg ht hp.le)).trans ((div_le_div_iff₀ hp (mul_pos hc ha)).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left hs hc.le]

/-- Translation by the target increment.
Separate the full steps from the remainder. The full steps cost a
bounded multiple of the energy at the signed rectangle displacement `d`. -/
theorem shiftEnergy_telescope (hf : HeightBound f K) (hm : Measurable f)
    (ht : 0 ≤ t) (hc : 0 < c) (ha : 0 < a) (hs : a*t/2 ≤ ρ) (hρ : 0 < ρ)
    (hd : c*ρ ≤ |d|) :
    shiftEnergy f t ≤ 2 * (2 / (c*a))^2 * shiftEnergy f d +
      2 * shiftEnergy f (t - (⌊t / |d|⌋₊ : ℝ)*|d|) := by
  let n := ⌊t / |d|⌋₊
  have hn : (n : ℝ) ≤ 2 / (c*a) := shift_steps_le ht hc ha hs hρ hd
  have hu := shiftEnergy_nat_mul hf hm n |d|
  rw [shiftEnergy_abs] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2) (shiftEnergy_nonneg f d))
  have he := shiftEnergy_split hf hm t (n*|d|)
  rw [← neg_sub t,shiftEnergy_neg,mul_add] at he
  rw [mul_assoc 2]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) le_rfl)

end
end Flows.Framework
