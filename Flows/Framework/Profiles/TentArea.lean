module

public import Flows.Framework.Profiles.TentKernel

/-! # Normalization of the height kernel -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Area. Integrate the affine formula separately
on either side of the peak. -/
theorem tent_area (hr : 0 < r) : (∫ s, tent r s) = 1 := by
  have hl : EqOn (tent r) (fun s => (r+s)/r^2) (uIcc (-r) 0) := by
    rw [uIcc_of_le (by linarith)]
    rintro s ⟨h,k⟩
    rw [tent,abs_of_nonpos k,sub_neg_eq_add,max_eq_left (by linarith)]
  have hu : EqOn (tent r) (fun s => (r-s)/r^2) (uIcc 0 r) := by
    rw [uIcc_of_le hr.le]
    rintro s ⟨h,k⟩
    rw [tent,abs_of_nonneg h,max_eq_left (by linarith)]
  have hs (s) (h : s ∉ Icc (-r) r) : tent r s = 0 :=
    tent_zero (le_of_not_gt fun ht => h (abs_le.mp ht.le))
  have hi := (continuous_tent r).intervalIntegrable (μ := volume)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-r) 0) (hi 0 r),
    intervalIntegral.integral_congr hl,intervalIntegral.integral_congr hu,
    intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const ((continuous_id' : Continuous (fun s : ℝ => s)).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const ((continuous_id' : Continuous (fun s : ℝ => s)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id,integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Integrability. Only a compact interval contributes. -/
theorem tent_integrable (r : ℝ) : Integrable (tent r) := by
  apply ((continuous_tent r).integrableOn_Icc (a := -r) (b := r)).integrable_of_forall_notMem_eq_zero
  exact fun s h => tent_zero (le_of_not_gt fun ht => h (abs_le.mp ht.le))

end
end Flows.Framework
