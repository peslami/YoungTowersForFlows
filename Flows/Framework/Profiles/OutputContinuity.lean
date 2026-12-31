module

public import Flows.Framework.Profiles.OutputGradient

/-! # Height regularity of the dyadic output -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology ENNReal
variable {r Q : ℝ}

/-- Pointwise derivative estimate.
The uniform slope bound of the kernel multiplies the absolute
integral of the input. -/
theorem average_slope_bound (hi : Integrable f) (r s : ℝ) :
    |deriv (tentAverage r f) s| ≤ 1/r^2 * ∫ t, |f t| := by
  obtain ⟨hj,he⟩ := tent_average_derivative hi r s
  rw [he.deriv,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono hj.abs (hi.abs.const_mul _) (fun t => ?_))
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := norm_deriv_le_of_lipschitz (x₀ := s-t) (tent_lipschitz r)
  rwa [Real.norm_eq_abs,Real.coe_nnabs,abs_of_nonneg (by positivity : 0 ≤ 1/r^2)] at h

/-- Pointwise output slope.
The second translate costs at most one more copy of the same bound. -/
theorem output_slope_bound (hi : Integrable f) (Q : ℝ) (i : ℕ) (s : ℝ) :
    |deriv (heightOutput Q i f) s| ≤ 2/(dyadicWidth Q i)^2 * ∫ t, |f t| := by
  let r := dyadicWidth Q i
  have hb := average_slope_bound hi r
  unfold heightOutput
  by_cases hj : i = 0
  · simp only [ite_eq_left hj]
    exact (hb s).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _))
  simp only [ite_eq_right hj]
  have h (x) := (tent_average_derivative hi r x).2.differentiableAt.hasDerivAt
  have he : deriv (fun x => tentAverage r f x - tentAverage r f (x-r)) s =
      deriv (tentAverage r f) s - deriv (tentAverage r f) (s-r) :=
    ((h s).sub ((h _).comp_sub_const s r)).deriv
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (hb s) (hb (s-r))).trans_eq ?_)
  unfold r
  ring

/-- Absolute continuity on every compact interval.
The pointwise derivative estimate gives a global Lipschitz bound. -/
theorem output_lipschitz (hi : Integrable f) (Q : ℝ) (i : ℕ) :
    LipschitzWith (Real.nnabs (2/(dyadicWidth Q i)^2 * ∫ t, |f t|)) (heightOutput Q i f) := by
  apply lipschitzWith_of_nnNorm_deriv_le (height_output_diff hi Q i)
  intro s
  rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,Real.coe_nnabs]
  exact (output_slope_bound hi Q i s).trans (le_abs_self _)

/-- Sobolev representative without modification.
Use the output itself as the continuous height representative. -/
theorem output_sobolev (hf : HeightBound f K) (hm : Measurable f)
    (hi : Integrable f) (Q : ℝ) (i : ℕ) :
    ∃ h : SobolevLine (heightOutput Q i f), h.value = heightOutput Q i f := by
  have hl := output_lipschitz hi Q i
  exact ⟨⟨_,EventuallyEq.rfl,fun a b => hl.lipschitzOnWith.absolutelyContinuousOnInterval,
    (memLp_two_iff_integrable_sq hl.continuous.measurable.aestronglyMeasurable).mpr
      (height_output_bound hf hm Q i).2.1,
    (memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).mpr
      (height_output_gradient hf hm hi Q i).2.1⟩,rfl⟩

end
end Flows.Framework
