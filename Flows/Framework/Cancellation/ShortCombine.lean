module

public import Flows.Framework.Cancellation.ShortMoment

/-! # Combining the two observation errors -/

@[expose] public section
namespace Flows.Framework.YoungStructure.Realization

/-- Observation errors at a common rate.
Use the smaller decay rate for both terms. The sum of the
prefactors also bounds both growth rates at nonnegative scales. -/
theorem short_combine {A B c d : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hd : 0 < d) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ ∀ q t x y z : ℝ, 0 ≤ q → 0 ≤ t →
      |x-y| ≤ A*Real.exp (-c*t) → |y-z| ≤ B*Real.exp (B*q-d*t) →
        |x-z| ≤ C*Real.exp (C*q-e*t) := by
  refine ⟨A+B,min c d,add_pos hA hB,lt_min hc hd,?_⟩
  intro q t x y z hq ht hxy hyz
  have hx : |x-y| ≤ A*Real.exp (A*q-min c d*t) := by
    apply hxy.trans
    simpa only [mul_zero,zero_sub,neg_mul] using
      replacement_le hA.le le_rfl (le_refl (0 : ℝ)) hq (min_le_left c d) ht
  have hy := hyz.trans (replacement_le hB.le le_rfl hq le_rfl (min_le_right c d) ht)
  refine (abs_sub_le x y z).trans ((add_le_add hx hy).trans ?_)
  rw [add_mul A B (Real.exp _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hq) le_rfl)) hA.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hq) le_rfl)) hB.le)

end Flows.Framework.YoungStructure.Realization
