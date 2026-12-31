module

public import Flows.Anosov.RelativeMotion.RelativeCircuit

/-! # Interval bounds for projected circuit times -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {a b x u y z v D H E η : ℝ} {w : ℝ → ℝ}

/-- Power of the label distance.
Use the diameter bound of the outer disk. -/
theorem labels_power (hy : y ∈ labels U) (hz : z ∈ labels U) (he : 0 < η) (he' : η ≤ 1) :
    |z-y| ≤ 4 * |z-y|^η := by
  have h : |z-y| ≤ 4 := by
    rw [← Real.dist_eq]
    exact (dist_triangle_right z y 0).trans
      ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)).trans (by linarith [U.size]))
  have h₁ : (1:ℝ) ≤ (4:ℝ)^η := Real.one_le_rpow (by norm_num) he.le
  exact (le_mul_of_one_le_right (abs_nonneg _) h₁).trans
    ((length_power (abs_nonneg _) (by norm_num) h he he').trans_eq (mul_comm _ _))

/-- Two integral bounds.
Combine the horizontal Hölder estimate with a uniform stable estimate. -/
theorem two_integrals (hy : y ∈ labels U) (hz : z ∈ labels U)
    (he : 0 < η) (he' : η ≤ 1) (hE : 0 ≤ E)
    {p q : ℝ → ℝ} (hp : ∀ s ∈ uIcc x u, |p s| ≤ H * |z-y|^η)
    (hq : ∀ t ∈ uIcc y z, |q t| ≤ E) :
    |(∫ s in x..u, p s) + (∫ t in y..z, q t)| ≤ (H*|u-x| + 4*E) * |z-y|^η := by
  have h₁ : |∫ s in x..u, p s| ≤ H * |z-y|^η * |u-x| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    exact (Real.norm_eq_abs _).trans_le (hp s (uIoc_subset_uIcc hs))
  have h₂ : |∫ t in y..z, q t| ≤ E * |z-y| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    exact (Real.norm_eq_abs _).trans_le (hq t (uIoc_subset_uIcc ht))
  refine (abs_add_le _ _).trans ((add_le_add h₁
    (h₂.trans (mul_le_mul_of_nonneg_left (labels_power hy hz he he') hE))).trans_eq ?_)
  ring

/-- Circuit estimate.
Allow either orientation of both pairs of labels. -/
theorem circuit_bound (hx : x ∈ labels U) (hu : u ∈ labels U)
    (hj : Icc a b ⊆ labels U) (he : 0 < η) (he' : η ≤ 1) (hE : 0 ≤ E)
    (hp : ∀ s ∈ uIcc x u, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      |horizontal U s y - horizontal U s z| ≤ H * |z-y|^η)
    (hq : ∀ t ∈ Icc a b, |vertical U u t - vertical U x t| ≤ E) :
    PowerBound (Icc a b) η (H*|u-x| + 4*E) ((A.coefficients U.b).time x u) := by
  intro y hy z hz
  rw [four_sides hx hu (hj hy) (hj hz)]
  exact two_integrals (hj hy) (hj hz) he he' hE (fun s hs => hp s hs y hy z hz)
    (fun t ht => hq t (ordConnected_Icc.uIcc_subset hy hz ht))

/-- Projected circuit estimate.
Apply projection after subtracting the stable reference value. -/
theorem projected_bound (hx : x ∈ labels U) (hu : u ∈ labels U)
    (hj : Icc a b ⊆ labels U) (hab : a < b) (hw : Weight (Icc a b) D w)
    (he : 0 < η) (he' : η ≤ 1) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hp : ∀ s ∈ uIcc x u, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      |horizontal U s y - horizontal U s z| ≤ H * |z-y|^η)
    (hq : ∀ t ∈ Icc a b,
      |vertical U u t - vertical U x t - w t * (vertical U u v - vertical U x v)| ≤ E) :
    PowerBound (Icc a b) η ((1+exp D/exp (-D))*(H*|u-x| + 4*E))
      (project w a b ((A.coefficients U.b).time x u)) := by
  have hl := hw.positive (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have h : PowerBound (Icc a b) η (H*|u-x| + 4*E) (fun y z =>
      (A.coefficients U.b).time x u y z - ell w y z * (vertical U u v - vertical U x v)) := by
    intro y hy z hz
    dsimp only
    rw [normalized_sides hx hu hj hy hz hw v]
    exact two_integrals (hj hy) (hj hz) he he' hE (fun s hs => hp s hs y hy z hz)
      (fun t ht => hq t (ordConnected_Icc.uIcc_subset hy hz ht))
  intro y hy z hz
  rw [← project_sub hl.ne' (vertical U u v - vertical U x v)]
  exact h.projected hw hab he he' (by positivity) y hy z hz

end Flows.Anosov.Relative
