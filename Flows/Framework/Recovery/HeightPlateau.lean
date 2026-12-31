module

public import Flows.Framework.Recovery.RecoveryShell
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth cutoffs with a fixed transition width -/

@[expose] public section
open MeasureTheory Set Filter Real
namespace Flows.Framework.HeightPartition
noncomputable section
open scoped Topology ContDiff
variable {R s : ℝ}

/-- Central cutoff.
The two translates of the smooth transition have disjoint
transition intervals for every nonnegative radius. -/
def plateau (R s : ℝ) := smoothTransition (R+1+s) + smoothTransition (R+1-s) - 1

/-- Unit central value.
Both transitions have reached one on the central interval. -/
theorem plateau_one (h : |s| ≤ R) : plateau R s = 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  unfold plateau
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1+s),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1-s)]
  norm_num

/-- Outer vanishing.
Beyond either edge one term vanishes and the other equals one. -/
theorem plateau_zero (hr : 0 ≤ R) (h : R+1 ≤ |s|) : plateau R s = 0 := by
  unfold plateau
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs] at h
    rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1+s),
      smoothTransition.zero_of_nonpos (by linarith : R+1-s ≤ 0)]
    ring
  rw [abs_of_nonpos hs] at h
  rw [smoothTransition.zero_of_nonpos (by linarith : R+1+s ≤ 0),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1-s)]
  ring

/-- Central cutoff bounds.
At least one summand is equal to one. -/
theorem plateau_range (hr : 0 ≤ R) (s : ℝ) : plateau R s ∈ Icc (0 : ℝ) 1 := by
  have h₁ := smoothTransition.nonneg (R+1+s)
  have h₂ := smoothTransition.nonneg (R+1-s)
  unfold plateau
  constructor
  · rcases le_total 0 s with hs|hs
    · linarith [smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1+s)]
    linarith [smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1-s)]
  linarith [smoothTransition.le_one (R+1+s),smoothTransition.le_one (R+1-s)]

/-- Monotonicity in the radius.
Both arguments increase with the radius. -/
theorem plateau_mono (s : ℝ) : Monotone fun R => plateau R s := by
  intro a b hab
  exact sub_le_sub (add_le_add
    (smoothTransition.monotone (by linarith : a+1+s ≤ b+1+s))
    (smoothTransition.monotone (by linarith : a+1-s ≤ b+1-s))) le_rfl

/-- Smoothness.
The absolute value of the height does not enter the formula. -/
theorem plateau_smooth (R : ℝ) : ContDiff ℝ ∞ (plateau R) := by
  unfold plateau
  fun_prop

end
end Flows.Framework.HeightPartition
