module

public import Flows.Framework.Visits.Visits

/-! # The supremum of the visit deficits

On an interval with enough visits the exponential is at most one.
For the other intervals a sum of measurable majorants has uniformly
bounded integral. This allows an exceptional set where the supremum
is infinite.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable {a A : ℝ}

/-- Exponential envelope. Include the empty
interval, which contributes one. -/
noncomputable def envelope (F : X → X) (Z : Set X) (A ε : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (Real.exp (ε * (n - A * count F Z n x)))

/-- Lower bound. The zeroth term fixes the
normalization from below. -/
theorem one_le_envelope (F : X → X) (Z : Set X) (A ε : ℝ) (x : X) :
    1 ≤ envelope F Z A ε x := by
  unfold envelope
  apply le_iSup_of_le 0
  simp [count,total]

/-- Exceptional contribution. Retain the
worst exponential growth only at a visit deficit. -/
noncomputable def excess (F : X → X) (Z : Set X) (a ε : ℝ) (n : ℕ) : X → ℝ≥0∞ :=
  {x | count F Z n x < a*n}.indicator (fun _ => ENNReal.ofReal (Real.exp (ε*n)))

/-- Majorization. Take the penalty per visit to
be the reciprocal of the threshold fraction. -/
theorem envelope_le (F : X → X) (Z : Set X) (ha : 0 < a) (he : 0 < ε) (x : X) :
    envelope F Z a⁻¹ ε x ≤ 1 + ∑' n, excess F Z a ε n x := by
  apply iSup_le
  intro n
  by_cases h : count F Z n x < a*n
  · apply le_trans _ (le_add_left (le_tsum (fun j => excess F Z a ε j x) n))
    rw [excess, indicator_of_mem (show x ∈ {z | count F Z n z < a*n} from h)]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_monotone
    have hn : 0 ≤ count F Z n x := total_nonneg F Z (fun _ => zero_le_one) n x
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (inv_nonneg.mpr ha.le) hn)) he.le
  · have hn : (n : ℝ) ≤ a⁻¹ * count F Z n x := by
      rw [inv_mul_eq_div,le_div_iff₀ ha,mul_comm]
      exact le_of_not_gt h
    apply le_trans _ le_self_add
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr hn)))

variable [MeasurableSpace X] {ν : Measure X}

/-- Measurable envelope. The supremum is countable. -/
theorem measurable_envelope (hf : Measurable F) (hz : MeasurableSet Z) (A ε : ℝ) :
    Measurable (envelope F Z A ε) :=
  Measurable.iSup fun n => (measurable_const.mul
    (measurable_const.sub (measurable_const.mul (measurable_count hf hz n)))).exp.ennreal_ofReal

/-- Deficit integral. One half of the exponential
rate absorbs the growth of the weight on each exceptional set. -/
theorem excess_integral (hf : Measurable F) (hz : MeasurableSet Z) (hC : 0 < C)
    (he : ε ≤ c/2) (n : ℕ)
    (hn : 1 ≤ n → ν {x | count F Z n x < a*n} ≤ ENNReal.ofReal (C*Real.exp (-c*n))) :
    (∫⁻ x, excess F Z a ε n x ∂ν) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-c/2)) ^ n := by
  cases n with
  | zero => simp [excess,count,total]
  | succ n =>
    rw [excess,lintegral_indicator (measurableSet_lt (measurable_count hf hz _) measurable_const),
      setLIntegral_const]
    refine (mul_le_mul_right (hn (Nat.succ_pos _)) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hC.le, ← Real.exp_nat_mul,mul_left_comm,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_monotone
    nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (n+1))]

end Flows.Framework.Visits
