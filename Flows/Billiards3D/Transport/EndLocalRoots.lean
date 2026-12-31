import Flows.Billiards3D.Transport.EndLocalSecant

/-! # Impact clocks expressed in simultaneous coordinates -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Root displacement.
For two impacts the sum of the radial speeds bounds the denominator. -/
theorem roots {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < d)
    (h : d ≤ u) : |u-v| ≤ |u^2-v^2|/d := by
  rw [le_div_iff₀ hd,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ u+v),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Cost for impact times. -/
def clockCost (R : ℝ) := 1+R+heightCost R

/-- Same-side impact times in flight coordinates.
The two contacts have radial velocities of the same sign. -/
theorem clock_gap {d u v : ℝ} (hd : d ∈ Ioc (0:ℝ) 1)
    (hp : ‖x.2‖ = 1) (hq : ‖y.2‖ = 1)
    (hx : ‖x.1-o‖ ≤ R) (hy : ‖y.1-o‖ ≤ R)
    (hx' : ‖x.1+u • x.2-o‖ = r) (hy' : ‖y.1+v • y.2-o‖ = r)
    (h : (d ≤ u+tanS o x ∧ 0 ≤ v+tanS o y) ∨
         (d ≤ -(u+tanS o x) ∧ 0 ≤ -(v+tanS o y))) :
    |u-v| ≤ clockCost R * dist x y / d := by
  have h₁ := norm_line_sq (c := o) (r := r) hp u
  have h₂ := norm_line_sq (c := o) (r := r) hq v
  rw [hx',sub_self] at h₁
  rw [hy',sub_self] at h₂
  have hh : |(u+tanS o x)-(v+tanS o y)| ≤ |(u+tanS o x)^2-(v+tanS o y)^2|/d := by
    rcases h with h|h
    · exact roots (hd.1.le.trans h.1) h.2 hd.1 h.1
    simpa only [neg_sq,neg_sub_neg,abs_sub_comm] using roots (hd.1.le.trans h.1) h.2 hd.1 h.1
  rw [show (u+tanS o x)^2-(v+tanS o y)^2 = tanH o r y-tanH o r x by linarith,
    abs_sub_comm (tanH o r y)] at hh
  have he := hh.trans (div_le_div_of_nonneg_right (height hp hq hx hy r) hd.1.le)
  have hl := (longitudinal hp hy).trans (le_div_self
    ((abs_nonneg _).trans (longitudinal hp hy)) hd.1 hd.2)
  rw [clockCost,add_mul (1+R),add_div]
  have hb := abs_sub ((u+tanS o x)-(v+tanS o y)) (tanS o x-tanS o y)
  rw [show u+tanS o x-(v+tanS o y)-(tanS o x-tanS o y) = u-v by ring] at hb
  linarith only [hb,he,hl]

/-- The longitudinal and radial coordinates. -/
theorem radial (hp : ‖x.2‖ = 1) (u : ℝ) (o : E3) :
    u+tanS o x = ⟪x.2,x.1+u • x.2-o⟫ := by
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp,
    tanS,real_inner_comm x.2]
  ring

end Flows.Billiards3D.Front.EndLocal
