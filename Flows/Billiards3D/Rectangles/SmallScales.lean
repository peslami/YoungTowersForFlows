import Flows.Billiards3D.Rectangles.SmallCompressed

/-! # SmallScales -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Block
variable {P κ e K D : ℝ}

/-- The graph error and its uniform coefficient
for a product of diameter at most P times the side length. -/
def sideError (C P e κ : ℝ) :=
  (1+C*(1+C))*(2*C*(P*e)^2 + e^κ*(P*e))

/-- Side cost. -/
def sideCost (C P : ℝ) := (1+C*(1+C))*(2*C*P^2 + P)

/-- Side estimate. -/
theorem side_estimate (hc : 2 ≤ C) (he : 0 < e) (he' : e ≤ 1)
    (hκ : κ ∈ Ioc (0:ℝ) 1) :
    sideError C P e κ ≤ sideCost C P * e^(1+κ) := by
  have hu : e^2 ≤ e^(1+κ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge he he' (by linarith [hκ.2])
  have hv : e^κ*e = e^(1+κ) := by rw [add_comm,Real.rpow_add_one he.ne']
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*C*P^2 by positivity)
  unfold sideError sideCost
  rw [mul_assoc _ (2*C*P^2 + P),add_mul (2*C*P^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = 2*C*P^2*e^2 + P*(e^κ*e) := by ring
    _ ≤ _ := by rw [hv]; exact add_le_add hh le_rfl

/-- Fix the circuit and coordinate constants
before the side length and the return spacing. -/
theorem choose_scales (hc : 2 ≤ C) (hp : 0 ≤ P) (D : ℝ) :
    ∃ R L : ℝ, 1 ≤ R ∧ D ≤ R ∧ 40*R^4 ≤ L ∧
      ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ κ ∈ Ioc (0:ℝ) 1,
        P*e ≤ R*e ∧ e^κ*(P*e) ≤ R*e^(1+κ) ∧
        3*sideError C P e κ ≤ R*e^(1+κ) ∧
        3*sideError C P e κ + 2*C*(P*e) ≤ R*e ∧
        sideError C P e κ ≤ L*e^(1+κ) := by
  let R := max (max 1 D) (max P (3*sideCost C P + 2*C*P))
  have hr : max 1 D ≤ R := le_max_left _ _
  have hq : max P (3*sideCost C P + 2*C*P) ≤ R := le_max_right _ _
  have hx := (le_max_left _ _).trans hq
  have hy := (le_max_right _ _).trans hq
  have ht : 0 ≤ sideCost C P := by unfold sideCost; positivity
  have hs : 3*sideCost C P ≤ R :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*C*P)).trans hy
  refine ⟨R,max (40*R^4) (sideCost C P),(le_max_left _ _).trans hr,
    (le_max_right _ _).trans hr,le_max_left _ _,fun e he he' κ hκ => ?_⟩
  have hu := side_estimate (P := P) hc he he' hκ
  have hv : e^(1+κ) ≤ e := by
    exact Real.rpow_le_self_of_le_one he.le he' (by linarith [hκ.1])
  have hw := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3)
  rw [← mul_assoc] at hw
  refine ⟨mul_le_mul_of_nonneg_right hx he.le,?_,
    hw.trans (mul_le_mul_of_nonneg_right hs (by positivity)),?_,
    hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · rw [add_comm,Real.rpow_add_one he.ne',mul_left_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hm := hw.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  refine (add_le_add hm le_rfl).trans ?_
  rw [← mul_assoc (2*C),← add_mul]
  exact mul_le_mul_of_nonneg_right hy he.le

end Block

end Flows.Billiards3D.Section
