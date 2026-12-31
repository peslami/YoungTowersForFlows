module

public import Flows.Framework.Profiles.EntryDecay
public import Flows.Framework.Profiles.TentDerivative
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the triangular average -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology ENNReal
variable {r Q : ℝ}

/-- Uniform slope bound.
Taking a positive part and an absolute value are contractions. -/
theorem tent_lipschitz (r : ℝ) : LipschitzWith (Real.nnabs (1/r^2)) (tent r) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,Real.dist_eq,tent,tent,← sub_div,abs_div,Real.coe_nnabs,abs_div,abs_one,
    div_mul_eq_mul_div,one_mul]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- Slope of the integrand.
For each fixed integration variable the Lipschitz constant is
bounded by the absolute input divided by the squared width. -/
theorem tent_product_lipschitz (r t z : ℝ) :
    LipschitzWith (Real.nnabs (1/r^2 * z)) (fun x => tent r (x-t) * z) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,← sub_mul,abs_mul,Real.coe_nnabs,abs_mul,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg z)
  simpa only [Real.dist_eq,sub_sub_sub_cancel_right,Real.coe_nnabs] using
    (tent_lipschitz r).dist_le_mul (x-t) (y-t)

/-- Derivative at each height.
At fixed height, reflection and translation preserve the full
set of differentiability of the tent. The Lipschitz majorant
is integrable for every integrable input. -/
theorem tent_average_derivative (hf : Integrable f) (r s : ℝ) :
    Integrable (fun t => deriv (tent r) (s-t) * f t) ∧
    HasDerivAt (tentAverage r f) (∫ t, deriv (tent r) (s-t) * f t) s := by
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun x t => tent r (x-t)*f t) (bound := fun t => 1/r^2 * f t)
    (F' := fun t => deriv (tent r) (s-t) * f t) (univ_mem)
    (Eventually.of_forall fun x => (tent_product hf.locallyIntegrable r x).aestronglyMeasurable)
    (tent_product hf.locallyIntegrable r s)
    (((measurable_deriv _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun t => (tent_product_lipschitz r t (f t)).lipschitzOnWith)
    (hf.const_mul _) ?_
  filter_upwards [(volume.measurePreserving_sub_left s).quasiMeasurePreserving.ae
    (tent_lipschitz r).ae_differentiableAt_real] with t ht
  exact (ht.hasDerivAt.comp_sub_const s t).mul_const (f t)

end
end Flows.Framework
