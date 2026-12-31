import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Flows.Billiards3D.Rotation.SmoothFlight

/-! # Smoothing in a flight chart -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

/-- Smoothing with the same Lipschitz constant. -/
theorem mollify {g : X → ℝ} {L : NNReal} (hg : LipschitzWith L g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : X → ℝ, ContDiff ℝ 1 f ∧ LipschitzWith L f ∧ ∀ x, |g x - f x| ≤ ε := by
  let μ := Measure.addHaar (G := X)
  let r := ε / (L+1:ℝ)
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:X) := ⟨r/2,r,by linarith,by linarith⟩
  let f := convolution (b.normed μ) g (ContinuousLinearMap.lsmul ℝ ℝ) μ
  have hi (x : X) : Integrable (fun y => b.normed μ y * g (x-y)) μ := by
    exact (b.continuous_normed.mul (hg.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (b.hasCompactSupport_normed.mul_right)
  have hf (x : X) : f x = ∫ y, b.normed μ y * g (x-y) ∂μ := rfl
  refine ⟨f,b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed hg.continuous.locallyIntegrable,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,hf,hf,← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((b.integrable_normed (μ := μ)).mul_const (L * dist x y)) ?_).trans ?_
    · filter_upwards with z
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed _)]
      exact mul_le_mul_of_nonneg_left (by
        simpa [dist_eq_norm] using hg.dist_le_mul (x-z) (y-z)) (b.nonneg_normed _)
    rw [integral_mul_const,b.integral_normed,one_mul]
  intro x
  rw [← Real.dist_eq,dist_comm]
  apply ContDiffBump.dist_normed_convolution_le hg.continuous.aestronglyMeasurable
  intro y hy
  refine (hg.dist_le_mul _ _).trans ?_
  have h : dist y x ≤ r := (mem_ball.mp hy).le
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) h dist_nonneg
    (by positivity : 0 ≤ (L:ℝ)+1)).trans_eq (by unfold r;field_simp)

end Flows.Billiards3D.Front.Smoothing
