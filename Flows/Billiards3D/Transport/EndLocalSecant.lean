import Flows.Billiards3D.Transport.EndLocalImpact

/-! # Variation of incidence data in a flight chart -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing

/-- Changing the time origin. -/
theorem shift (τ s : ℝ) (x : X) : Smoothing.chart τ (x,s) = flow0 (τ-s) x := by
  simp [Smoothing.chart,flow0,← neg_sub s τ,sub_eq_add_neg]
  module

/-- Distance to a lifted obstacle in the chart. -/
theorem reach {τ R : ℝ} {o : E3} (hp : ‖x.2‖ = 1)
    (hx : ‖x.1-o‖ ≤ R) (hs : |s-τ| ≤ 1) :
    ‖(Smoothing.chart τ (x,s)).1-o‖ ≤ R+1 := by
  change ‖x.1-(s-τ) • x.2-o‖ ≤ _
  rw [sub_right_comm]
  refine (norm_sub_le _ _).trans (add_le_add hx ?_)
  rwa [norm_smul,hp,mul_one,Real.norm_eq_abs]

/-- Secant estimate for the longitudinal coordinate. -/
theorem longitudinal {R : ℝ} {o : E3} (hp : ‖x.2‖ = 1)
    (hy : ‖y.1-o‖ ≤ R) :
    |tanS o x-tanS o y| ≤ (1+R)*dist x y := by
  have hh : tanS o x-tanS o y = ⟪x.1-y.1,x.2⟫ + ⟪y.1-o,x.2-y.2⟫ := by
    rw [show x.1-y.1 = (x.1-o)-(y.1-o) by abel,inner_sub_left,inner_sub_right,tanS,tanS]
    ring
  have hR := (norm_nonneg _).trans hy
  rw [hh,dist_eq_norm,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_)
    ((abs_real_inner_le_norm _ _).trans ?_))
  · rw [hp,mul_one]; exact norm_fst_le (x-y)
  exact mul_le_mul hy (norm_snd_le (x-y)) (norm_nonneg _) hR

/-- Secant constant for the signed height. -/
def heightCost (R : ℝ) := 2*R+(1+R)*(2*R)

/-- Secant estimate for the signed height. -/
theorem height {R : ℝ} {o : E3} (hp : ‖x.2‖ = 1) (hq : ‖y.2‖ = 1)
    (hx : ‖x.1-o‖ ≤ R) (hy : ‖y.1-o‖ ≤ R) (r : ℝ) :
    |tanH o r x-tanH o r y| ≤ heightCost R*dist x y := by
  have hR := (norm_nonneg _).trans hy
  have hi := abs_norm_sub_norm_le (x.1-o) (y.1-o)
  rw [sub_sub_sub_cancel_right] at hi
  have h₁ : |‖x.1-o‖-‖y.1-o‖| ≤ dist x y := by rw [dist_eq_norm]; exact hi.trans (norm_fst_le (x-y))
  have h₂ := abs_tanS_le hp hx
  have h₃ := abs_tanS_le hq hy
  rw [tanH_eq hp,tanH_eq hq,sub_sub_sub_cancel_right,sub_sub_sub_comm,
    sq_sub_sq,sq_sub_sq,heightCost,add_mul (2*R)]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by positivity)
  rw [abs_mul,mul_comm (1+R),mul_assoc (2*R)]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (longitudinal hp hy)
    (abs_nonneg _) (by positivity)

end Flows.Billiards3D.Front.EndLocal
