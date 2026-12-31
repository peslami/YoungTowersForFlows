module

public import Flows.Framework.Profiles.HeightConvolution

/-! # Sharp height estimates for dyadic outputs -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology ENNReal
variable {r Q : ℝ}

/-- Difference of two height profiles.
A common bound doubles under subtraction. -/
theorem HeightBound.difference (hf : HeightBound f K) (hg : HeightBound g K)
    (hm : Measurable f) (hn : Measurable g) :
    HeightBound (fun s => f s - g s) (2*K) := by
  have h₁ : WeightedHeight f 0 0 K := by simpa [WeightedHeight] using hf
  have h₂ : WeightedHeight g 0 0 K := by simpa [WeightedHeight] using hg
  simpa [WeightedHeight] using h₁.difference h₂ (hm.sub hn)

/-- Translated difference.
Subtract a translate of the same function at any displacement. -/
theorem HeightBound.shift_sub (hf : HeightBound f K) (hm : Measurable f) (r : ℝ) :
    HeightBound (fun s => f s - f (s-r)) (2*K) :=
  hf.difference (hf.translated (a := r) (Eventually.of_forall fun _ => rfl))
    hm (hm.comp (measurable_id.sub measurable_const))

/-- Output norm.
A positive index uses two translates of the triangular average. -/
theorem height_output_bound (hf : HeightBound f K) (hm : Measurable f) (Q : ℝ) (i : ℕ) :
    HeightBound (heightOutput Q i f) (2*K) := by
  have hr : 0 < dyadicWidth Q i := by unfold dyadicWidth; positivity
  have hh := hf.average hm hr
  have he : Measurable (tentAverage (dyadicWidth Q i) f) :=
    (((continuous_tent _).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  unfold heightOutput
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact hh.mono (by linarith [hf.1])
  simp only [ite_eq_right hi]
  exact hh.shift_sub he _

/-- Differentiability of the output.
Both translated averages are differentiable at every height. -/
theorem height_output_diff (hi : Integrable f) (Q : ℝ) (i : ℕ) :
    Differentiable ℝ (heightOutput Q i f) := by
  have h (s) := (tent_average_derivative hi (dyadicWidth Q i) s).2
  intro s
  unfold heightOutput
  by_cases hj : i = 0
  · simp only [ite_eq_left hj]
    exact (h s).differentiableAt
  simp only [ite_eq_right hj]
  exact ((h s).sub ((h _).comp_sub_const s (dyadicWidth Q i))).differentiableAt

/-- Output derivative.
The bound is four times the reciprocal width times the
input norm bound, uniformly in the index. -/
theorem height_output_gradient (hf : HeightBound f K) (hm : Measurable f)
    (hi : Integrable f) (Q : ℝ) (i : ℕ) :
    HeightBound (deriv (heightOutput Q i f)) (4/dyadicWidth Q i*K) := by
  let r := dyadicWidth Q i
  have hr : 0 < r := by unfold r dyadicWidth; positivity
  have hh := tent_average_gradient hr hm hi hf
  by_cases hj : i = 0
  · unfold heightOutput
    simp only [ite_eq_left hj]
    exact hh.mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hr.le) hf.1)
  have he : deriv (heightOutput Q i f) = fun s =>
      deriv (tentAverage r f) s - deriv (tentAverage r f) (s-r) := by
    funext s
    have h (x) := (tent_average_derivative hi r x).2.differentiableAt.hasDerivAt
    unfold heightOutput
    simp only [ite_eq_right hj]
    exact ((h s).sub ((h _).comp_sub_const s r)).deriv
  rw [he,show 4/dyadicWidth Q i*K = 2*(2/r*K) by unfold r; ring]
  exact hh.shift_sub (measurable_deriv _) r

end
end Flows.Framework
