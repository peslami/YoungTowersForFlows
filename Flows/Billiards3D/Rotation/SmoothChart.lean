import Flows.Billiards3D.Rotation.SmoothConvolution

/-! # Differentiating flight coordinates -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

/-- Vanishing derivative in the direction of flight. -/
def FlatAt (H : J → ℝ) (x : J) := fderiv ℝ H x ((x.1.2,0),1) = 0

/-- Smooth flight coordinates. -/
theorem smooth_chart (τ : ℝ) : ContDiff ℝ 1 (chart τ) := by
  unfold chart
  fun_prop

/-- Differential at an arbitrary state. -/
theorem chart_deriv (τ : ℝ) (x v : J) :
    fderiv ℝ (chart τ) x v =
      (v.1.1 - ((x.2-τ) • v.1.2 + v.2 • x.1.2),v.1.2) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have h := ((hi.fst.fst.sub ((hi.snd.sub_const τ).smul hi.fst.snd)).prodMk hi.fst.snd)
  rw [show fderiv ℝ (chart τ) x = _ from h.fderiv]
  rfl

/-- First integral of the free motion. -/
theorem flat_chart {f : X → ℝ} (hf : ContDiff ℝ 1 f) (τ : ℝ) (x : J) :
    FlatAt (f ∘ chart τ) x := by
  rw [FlatAt,fderiv_comp _ (hf.differentiable one_ne_zero _)
    ((smooth_chart τ).differentiable one_ne_zero _),ContinuousLinearMap.comp_apply,chart_deriv]
  simp
  exact map_zero _

/-- Angular derivative on a unit time window. -/
theorem angular_chart {f : X → ℝ} {L : NNReal} (hf : ContDiff ℝ 1 f)
    (hl : LipschitzWith L f) {τ : ℝ} {x : J} (hx : |x.2-τ| ≤ 1) (a : E3) :
    |angularTest (f ∘ chart τ) x a| ≤ L * ‖a‖ := by
  rw [angularTest,fderiv_comp _ (hf.differentiable one_ne_zero _)
    ((smooth_chart τ).differentiable one_ne_zero _),ContinuousLinearMap.comp_apply,chart_deriv,
    ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    (norm_fderiv_le_of_lipschitz ℝ hl) ?_ (norm_nonneg _) (by positivity))
  simp only [zero_smul,add_zero,zero_sub,Prod.norm_def,norm_neg,norm_smul,Real.norm_eq_abs]
  exact max_le (mul_le_of_le_one_left (norm_nonneg _) hx) le_rfl

end Flows.Billiards3D.Front.Smoothing
