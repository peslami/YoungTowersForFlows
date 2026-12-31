module

public import Flows.Framework.Suspension.RectangleWeights

/-! # Distortion of the integrated weights

The same image mass occurs in the difference estimate and the lower
bound. It therefore cancels in the relative estimate uniformly in
the branch.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)
include D
variable [IsFiniteMeasure ν] [MetricSpace X] {C a K ζ : ℝ}

/-- Absolute difference. Integrate the uniform
Hölder bound in the past coordinate. -/
theorem weight_difference (hu : ∀ p, H p ≤ C)
    (hh : ∀ x x' y, |H (x,y) - H (x',y)| ≤ K * dist x x' ^ ζ) (i : ι) (x x' : X) :
    |weight B ν H i x - weight B ν H i x'| ≤
      K * dist x x' ^ ζ * ν.real (range (B.stable i)) := by
  rw [weight,weight,← integral_sub (D.fiber hu x _) (D.fiber hu x' _),← Real.norm_eq_abs,
    ← measureReal_restrict_apply_univ]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact hh x x' y)

/-- Relative difference. Divide by the uniform
density lower bound to remove the image mass. -/
theorem weight_relative (hu : ∀ p, H p ≤ C) (ha : 0 < a) (hl : ∀ p, a ≤ H p)
    (hK : 0 ≤ K) (hh : ∀ x x' y, |H (x,y) - H (x',y)| ≤ K * dist x x' ^ ζ)
    (i : ι) (x x' : X) :
    |weight B ν H i x - weight B ν H i x'| ≤
      K / a * dist x x' ^ ζ * weight B ν H i x' := by
  refine (D.weight_difference hu hh i x x').trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.weight_lower hu hl i x')
    (mul_nonneg (div_nonneg hK ha.le) (Real.rpow_nonneg dist_nonneg _)))
  exact le_of_eq (by field_simp)

variable [Countable ι] [StandardBorelSpace Y]

/-- Logarithmic difference. Apply the inequality
for the logarithm of a positive ratio in both directions. -/
theorem weight_logs (hu : ∀ p, H p ≤ C) (ha : 0 < a) (hl : ∀ p, a ≤ H p)
    (hK : 0 ≤ K) (hh : ∀ x x' y, |H (x,y) - H (x',y)| ≤ K * dist x x' ^ ζ)
    (i : ι) (x x' : X) :
    |Real.log (weight B ν H i x) - Real.log (weight B ν H i x')| ≤
      K / a * dist x x' ^ ζ := by
  have hp := D.weight_positive hu ha hl i
  have he (u v : X) : Real.log (weight B ν H i u) - Real.log (weight B ν H i v) ≤
      K / a * dist u v ^ ζ := by
    rw [← Real.log_div (hp u).ne' (hp v).ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (hp u) (hp v))).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ (hp v),add_mul,one_mul,← sub_le_iff_le_add]
    exact (le_abs_self _).trans (D.weight_relative hu ha hl hK hh i u v)
  exact abs_sub_le_iff.mpr ⟨he x x',by rw [dist_comm]; exact he x' x⟩

/-- Distortion data. The branch contractions and
density estimates supply the hypotheses for word distortion. -/
theorem distortion (hu : ∀ p, H p ≤ C) (ha : 0 < a) (hl : ∀ p, a ≤ H p)
    (hK : 0 ≤ K) (hh : ∀ x x' y, |H (x,y) - H (x',y)| ≤ K * dist x x' ^ ζ)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hz : 0 < ζ)
    (hd : ∀ x y : X, dist x y ≤ 1)
    (hc : ∀ i x y, dist (B.inverse i x) (B.inverse i y) ≤ lam * dist x y) :
    Past.Distortion B (weight B ν H) lam ζ (K / a) :=
  ⟨hd,D.weight_positive hu ha hl,h0,h1,hz,div_nonneg hK ha.le,hc,
    D.weight_logs hu ha hl hK hh⟩

end Flows.Framework.RectangleLaw
