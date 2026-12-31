module

public import Flows.Framework.Visits.BranchVisits

/-! # Decay of the integral of the exponential visit penalty

Count all visits, using only the initial visit in each block to obtain
a strict decrease. The estimate on a block applies to every measurable
nonnegative function of the future at the end of that block.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable {k : ℕ} {δ : ℝ}

/-- Exponential penalty. A visit multiplies the
value by the exponential of minus one. -/
noncomputable def discount (F : X → X) (Z : Set X) (n : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-count F Z n x))

/-- First block. When the initial point belongs to
the visiting set the first block costs at least half the value of
the remaining segment. -/
theorem block (F : X → X) (Z : Set X) (hk : 0 < k) (n : ℕ) (x : X) :
    discount F Z (k+n) x + ENNReal.ofReal (1/2) *
      Z.indicator (fun y => discount F Z n (F^[k] y)) x ≤ discount F Z n (F^[k] x) := by
  have hn : 0 ≤ count F Z k x := total_nonneg F Z (fun _ => zero_le_one) k x
  have he : discount F Z (k+n) x = discount F Z k x * discount F Z n (F^[k] x) := by
    unfold discount count
    rw [total_add,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [he]
  by_cases hx : x ∈ Z
  · have hv : 1 ≤ count F Z k x := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [count_head,indicator_of_mem hx]
      exact le_add_of_nonneg_left (total_nonneg F Z (fun _ => zero_le_one) _ _)
    have hu : discount F Z k x ≤ ENNReal.ofReal (1/2) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (count F Z k x)])
    rw [indicator_of_mem hx,← add_mul]
    have hb : discount F Z k x + ENNReal.ofReal (1/2) ≤ 1 := by
      refine (add_le_add_left hu _).trans ?_
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact mul_le_of_le_one_left (by exact bot_le) hb
  · rw [indicator_of_notMem hx,mul_zero,add_zero]
    exact mul_le_of_le_one_left bot_le
      (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn)))

variable [MeasurableSpace X] {ν : Measure X}

/-- Measurable penalty. The count depends on only
finitely many iterates. -/
theorem measurable_discount (hf : Measurable F) (hz : MeasurableSet Z) (n : ℕ) :
    Measurable (discount F Z n) :=
  (measurable_count hf hz n).neg.exp.ennreal_ofReal

/-- Integral recurrence. The reciprocal decay factor
is one plus half the uniform lower bound for visits. -/
theorem VisitLower.recurrence (h : VisitLower F Z ν k δ)
    (hf : MeasurePreserving F ν ν) (hz : MeasurableSet Z)
    (hk : 0 < k) (hd : 0 < δ) (n : ℕ) :
    ENNReal.ofReal (1+δ/2) * (∫⁻ x, discount F Z (k+n) x ∂ν) ≤
      ∫⁻ x, discount F Z n x ∂ν := by
  have hm := measurable_discount hf.measurable hz
  have he := lintegral_mono (μ := ν) (block F Z hk n)
  rw [lintegral_add_left (hm _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator hz, (hf.iterate k).lintegral_comp (hm n)] at he
  have hu := le_self_add.trans he
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    add_mul,one_mul]
  refine le_trans (add_le_add_right ?_ _) he
  rw [show δ/2 = 1/2*δ by ring, ENNReal.ofReal_mul (by norm_num),mul_assoc]
  exact mul_le_mul_right ((mul_le_mul_right hu _).trans (h _ (hm n))) _

end Flows.Framework.Visits
