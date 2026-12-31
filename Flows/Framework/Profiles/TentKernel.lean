module

public import Flows.Framework.Profiles.QuarterDifference
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The triangular smoothing kernel -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Triangular kernel.
The squared width normalizes the area to one. -/
def tent (r s : ℝ) : ℝ := max (r-|s|) 0 / r^2

/-- Continuity. Both linear pieces meet at the peak. -/
theorem continuous_tent (r : ℝ) : Continuous (tent r) := by
  unfold tent
  fun_prop

/-- Nonnegativity. The denominator is a square. -/
theorem tent_nonneg (r s : ℝ) : 0 ≤ tent r s :=
  div_nonneg (le_max_right _ _) (sq_nonneg _)

/-- Support. Both endpoints have value zero. -/
theorem tent_zero {s : ℝ} (h : r ≤ |s|) : tent r s = 0 := by
  rw [tent,max_eq_right (sub_nonpos.mpr h),zero_div]

/-- Refinement of the triangular kernel.
The three translates agree with the coarser kernel on each
linear piece, including the endpoints. -/
theorem tent_refinement (hr : 0 < r) (s : ℝ) :
    4 * tent (2*r) s = 2 * tent r s + tent r (s-r) + tent r (s+r) := by
  have he : max (2*r-|s|) 0 =
      2*max (r-|s|) 0 + max (r-|s-r|) 0 + max (r-|s+r|) 0 := by
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> linarith
  unfold tent
  rw [he]
  field_simp
  ring

end
end Flows.Framework
