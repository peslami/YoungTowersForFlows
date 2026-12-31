module

public import Flows.Framework.Profiles.TentSquareNorm

/-! # Pointwise bounds for the output operator -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology ENNReal
variable {r Q : ℝ}

/-- Value and derivative of the average.
Both kernel norms can be bounded by twice the inverse squared
width when the width does not exceed one. -/
theorem average_pointwise (hm : Measurable f) (hi : Integrable f)
    (hf : HeightBound f K) (hr : 0 < r) (hl : r ≤ 1) (s : ℝ) :
    |tentAverage r f s| ≤ 2/r^2*K ∧ |deriv (tentAverage r f) s| ≤ 2/r^2*K := by
  have hu : Real.sqrt (1/r) ≤ 2/r^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    field_simp
    linarith [show r^3 ≤ 1 from pow_le_one₀ hr.le hl]
  have hv : Real.sqrt (2/r^3) ≤ 2/r^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    field_simp
    linarith
  rw [(tent_average_derivative hi r s).2.deriv]
  exact ⟨convolution_pointwise (continuous_tent r).measurable
    ((tent_square_norm hr).mono hu) hm hf s,
    convolution_pointwise (measurable_deriv _) ((tent_gradient_norm hr).mono hv) hm hf s⟩

/-- Uniform value and derivative bounds.
Only the positive indices require the second translate. -/
theorem output_pointwise (hm : Measurable f) (hi : Integrable f)
    (hf : HeightBound f K) (hq : 0 ≤ Q) (j : ℕ) (s : ℝ) :
    |heightOutput Q j f s| ≤ 4/(dyadicWidth Q j)^2*K ∧
      |deriv (heightOutput Q j f) s| ≤ 4/(dyadicWidth Q j)^2*K := by
  obtain ⟨hr,h₁,h₂⟩ := width_bounds hq j
  have h := average_pointwise hm hi hf hr (h₁.trans h₂)
  let r := dyadicWidth Q j
  have he : 4/(dyadicWidth Q j)^2*K = 2/r^2*K + 2/r^2*K := by unfold r; ring
  rw [he]
  unfold heightOutput
  by_cases hj : j = 0
  · simp only [ite_eq_left hj]
    have hp := hf.1
    exact ⟨(h s).1.trans (le_add_of_nonneg_right (by positivity)),
      (h s).2.trans (le_add_of_nonneg_right (by positivity))⟩
  simp only [ite_eq_right hj]
  have hd (x) := (tent_average_derivative hi r x).2.differentiableAt.hasDerivAt
  have hw : deriv (fun x => tentAverage r f x - tentAverage r f (x-r)) s =
      deriv (tentAverage r f) s - deriv (tentAverage r f) (s-r) :=
    ((hd s).sub ((hd _).comp_sub_const s r)).deriv
  rw [hw]
  exact ⟨(abs_sub _ _).trans (add_le_add (h s).1 (h (s-r)).1),
    (abs_sub _ _).trans (add_le_add (h s).2 (h (s-r)).2)⟩

/-- Pointwise cost of translating height.
Apply the uniform derivative estimate to the entire line. -/
theorem output_displacement (hm : Measurable f) (hi : Integrable f)
    (hf : HeightBound f K) (hq : 0 ≤ Q) (j : ℕ) (s t : ℝ) :
    |heightOutput Q j f s - heightOutput Q j f t| ≤ 4/(dyadicWidth Q j)^2*K*|s-t| := by
  have hp : 0 ≤ 4/(dyadicWidth Q j)^2*K := by have := hf.1; positivity
  have hl : LipschitzWith (Real.nnabs (4/(dyadicWidth Q j)^2*K)) (heightOutput Q j f) := by
    apply lipschitzWith_of_nnNorm_deriv_le (height_output_diff hi Q j)
    intro x
    rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,Real.coe_nnabs,abs_of_nonneg hp]
    exact (output_pointwise hm hi hf hq j x).2
  simpa only [Real.dist_eq,Real.coe_nnabs,abs_of_nonneg hp] using hl.dist_le_mul s t

end
end Flows.Framework
