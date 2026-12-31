module

public import Flows.Framework.InvariantDensity.ReferenceLaw

/-! # Relative estimates for positive functions

A logarithmic Hölder estimate compares values multiplicatively.
Integration turns that comparison into pointwise bounds involving
the mass of the function.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}

/-- Logarithmic regularity. Both positivity
and the estimate hold at every point of the coordinate space. -/
structure LogRegular (f : X → ℝ) (ζ D : ℝ) : Prop where
  pos : ∀ x, 0 < f x
  logs : ∀ x y, |Real.log (f x) - Real.log (f y)| ≤ D * dist x y ^ ζ

namespace LogRegular
omit [MeasurableSpace X] in
/-- Ratio estimate. Exponentiation gives a
multiplicative bound in the ordered pair of points. -/
theorem compare (h : LogRegular f ζ D) (x y : X) :
    f x ≤ Real.exp (D * dist x y ^ ζ) * f y := by
  have he := sub_le_iff_le_add.mp ((le_abs_self _).trans (h.logs x y))
  simpa [Real.exp_add,Real.exp_log (h.pos _)] using Real.exp_le_exp.mpr he

omit [MeasurableSpace X] in
/-- Converse comparison. The ordered estimate in
both directions recovers the absolute logarithmic difference. -/
theorem of_compare (hp : ∀ x, 0 < f x)
    (hh : ∀ x y, f x ≤ Real.exp (D * dist x y ^ ζ) * f y) : LogRegular f ζ D := by
  have he (x y : X) : Real.log (f x) - Real.log (f y) ≤ D * dist x y ^ ζ := by
    rw [sub_le_iff_le_add,Real.log_le_iff_le_exp (hp x),Real.exp_add,Real.exp_log (hp y)]
    exact hh x y
  exact ⟨hp,fun x y => abs_sub_le_iff.mpr ⟨he x y,by rw [dist_comm]; exact he y x⟩⟩

omit [MeasurableSpace X] in
/-- Global ratio. The diameter bound removes
the distance from the estimate. -/
theorem global (h : LogRegular f ζ D) (hd : ∀ x y : X, dist x y ≤ 1)
    (hz : 0 < ζ) (hD : 0 ≤ D) (x y : X) : f x ≤ Real.exp D * f y :=
  (h.compare x y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hD (Real.rpow_le_one dist_nonneg (hd x y) hz.le))) (h.pos y).le)

/-- Upper bound from the integral. Fix the first
point and integrate the comparison in the second coordinate. -/
theorem upper (h : LogRegular f ζ D) (hd : ∀ x y : X, dist x y ≤ 1)
    (hz : 0 < ζ) (hD : 0 ≤ D) (hm : μ univ = 1) (x : X) :
    ENNReal.ofReal (f x) ≤ ENNReal.ofReal (Real.exp D) * ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he := lintegral_mono (μ := μ) (f := fun _ => ENNReal.ofReal (f x))
    (g := fun y => ENNReal.ofReal (Real.exp D) * ENNReal.ofReal (f y))
    (fun y => by
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (h.global hd hz hD x y))
  rwa [lintegral_const,hm,mul_one] at he

/-- Two-sided bounds. For a density of integral
one both bounds depend only on the logarithmic constant. -/
theorem bounds (h : LogRegular f ζ D) (hd : ∀ x y : X, dist x y ≤ 1)
    (hz : 0 < ζ) (hD : 0 ≤ D) (hm : μ univ = 1)
    (hi : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) = 1) (x : X) :
    Real.exp (-D) ≤ f x ∧ f x ≤ Real.exp D := by
  have hu := h.upper hd hz hD hm x
  rw [hi,mul_one,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hu
  refine ⟨?_,hu⟩
  have hl := lintegral_mono (μ := μ) (f := fun y => ENNReal.ofReal (f y))
    (g := fun _ => ENNReal.ofReal (Real.exp D * f x))
    (fun y => ENNReal.ofReal_le_ofReal (h.global hd hz hD y x))
  rw [hi,lintegral_const,hm,mul_one,← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (mul_pos (Real.exp_pos _) (h.pos _)).le] at hl
  rwa [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]

end LogRegular
end Flows.Framework
