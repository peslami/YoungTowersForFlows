module

public import Flows.Framework.Profiles.EntryEstimates

/-! # Square norms of the triangular kernel and its derivative -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology ENNReal
variable {r Q : ℝ}

/-- Square norm of the kernel.
Bound one factor by the peak and integrate the other. -/
theorem tent_square_norm (hr : 0 < r) :
    HeightBound (tent r) (Real.sqrt (1/r)) := by
  refine HeightBound.majorize (continuous_tent r).measurable
    ((tent_integrable r).const_mul (1/r)) (fun s => ?_) (Real.sqrt_nonneg _) ?_
  · rw [sq]
    apply mul_le_mul_of_nonneg_right _ (tent_nonneg _ _)
    rw [tent,show 1/r = r/r^2 by field_simp]
    exact div_le_div_of_nonneg_right (max_le (sub_le_self _ (abs_nonneg _)) hr.le) (sq_nonneg _)
  rw [integral_const_mul,tent_area hr,mul_one,Real.sq_sqrt (by positivity)]

/-- Square norm of the derivative.
The slope bound multiplies the integral of the absolute derivative. -/
theorem tent_gradient_norm (hr : 0 < r) :
    HeightBound (deriv (tent r)) (Real.sqrt (2/r^3)) := by
  obtain ⟨hi,he⟩ := tent_derivative hr
  refine HeightBound.majorize (measurable_deriv _) (hi.abs.const_mul (1/r^2))
    (fun s => ?_) (Real.sqrt_nonneg _) ?_
  · rw [← sq_abs,sq]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := norm_deriv_le_of_lipschitz (x₀ := s) (tent_lipschitz r)
    rwa [Real.norm_eq_abs,Real.coe_nnabs,abs_of_nonneg (by positivity : 0 ≤ 1/r^2)] at h
  rw [integral_const_mul,he,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

/-- Pointwise convolution estimate.
Reflection about the evaluation height preserves the square
integral of the first factor. -/
theorem convolution_pointwise (hm : Measurable f) (hf : HeightBound f K)
    (hn : Measurable g) (hg : HeightBound g L) (s : ℝ) :
    |∫ t, f (s-t) * g t| ≤ K*L := by
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hf.2.1
  have hj := (memLp_two_iff_integrable_sq hn.aestronglyMeasurable).mpr hg.2.1
  have hw : MemLp (fun t => f (s-t)) 2 volume :=
    hi.comp_measurePreserving (volume.measurePreserving_sub_left s)
  refine abs_integral_le_integral_abs.trans ((height_product_le hw hj).trans ?_)
  have he : heightSize (fun t => f (s-t)) = heightSize f := by
    unfold heightSize
    rw [integral_sub_left_eq_self (fun t => f t ^ 2) volume s]
  rw [he]
  exact mul_le_mul hf.size hg.size (Real.sqrt_nonneg _) hf.1

end
end Flows.Framework
