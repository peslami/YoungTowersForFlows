module

public import Flows.Anosov.Passages.TransverseLogWeight

/-! # Differences of the potential along two orbits -/

@[expose] public section
open Set MeasureTheory Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {M X : Type} [MetricSpace M] [ChartedSpace Space M] [MetricSpace X]
    {D : Set X} {c L C α β K s b : ℝ} {A : Flow M} {φ : M → ℝ} {p q : X → M}

/-- Signed orbital difference.
Evaluate the potential at the two points after motion in the prescribed direction. -/
def difference (A : Flow M) (φ : M → ℝ) (s : ℝ) (p q : X → M) (x : X) (t : ℝ) :=
  φ (A.act (s*t) (p x)) - φ (A.act (s*t) (q x))

omit [MetricSpace X] in
/-- Decay for contracting pairs.
Apply the Hölder estimate of the potential to the exponentially decreasing distance. -/
theorem difference_decay (hα : 0 < α) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hφ : ∀ x y, |φ x - φ y| ≤ b * dist x y ^ α)
    {x : X} {t : ℝ} (hp : dist (A.act (s*t) (p x)) (A.act (s*t) (q x)) ≤ K*exp (-c*t)) :
    |difference A φ s p q x t| ≤ b*K^α * exp (-(α*c)*t) := by
  refine (hφ _ _).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hp hα.le) hb).trans_eq ?_)
  rw [Real.mul_rpow hK (exp_pos _).le,← Real.exp_mul,← mul_assoc]
  congr 2
  ring

/-- Change of label.
Combine exponential growth of separation with the two Hölder bounds. -/
theorem changed_label (hα : 0 < α) (hb : 0 ≤ b) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hφ : ∀ x y, |φ x - φ y| ≤ b * dist x y ^ α)
    {x y : X} {t : ℝ}
    (hg : ∀ u v, dist (A.act (s*t) u) (A.act (s*t) v) ≤ K * exp (L*t) * dist u v)
    (hp : dist (p x) (p y) ≤ C * dist x y ^ β) :
    |φ (A.act (s*t) (p x)) - φ (A.act (s*t) (p y))| ≤
      b * (K*C)^α * dist x y ^ (β*α) * exp ((L*α)*t) := by
  have he := (hg _ _).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have hh : dist (A.act (s*t) (p x)) (A.act (s*t) (p y)) ≤
      K*C * dist x y ^ β * exp (L*t) := he.trans_eq (by ring)
  refine (hφ _ _).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hh hα.le) hb).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (exp_pos _).le,
    Real.mul_rpow (mul_nonneg hK hC) (Real.rpow_nonneg dist_nonneg _),
    ← Real.rpow_mul dist_nonneg,← Real.exp_mul,show L*t*α = L*α*t by ring]
  ring

end Flows.Anosov.Transverse
