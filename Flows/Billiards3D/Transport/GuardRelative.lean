import Flows.Billiards3D.Transport.GuardPoint

/-! # Grazing bounds in the original label measure -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

open Rotation
variable {z a : E2} {r d L : ℝ} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
/-- Conversion from normalized area to the label scale. -/
theorem plane_loss {U : Set E2} {M : ℝ} (hr : 0 < r) (hu : MeasurableSet U)
    (hb : volume.real (ball z r ∩ U) / volume.real (ball z r) ≤ M) :
    planeLabels z r U ≤ ENNReal.ofReal (Real.pi*M) := by
  rw [planeLabels,smul_apply,smul_eq_mul,Measure.restrict_apply hu,inter_comm,
    ← ofReal_measureReal,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [volume_real_ball z hr] at hb
  exact le_trans (le_of_eq (by field_simp [Real.pi_ne_zero])) (mul_le_mul_of_nonneg_left hb Real.pi_pos.le)

/-- The cutoff along the collision sequence. -/
def χ (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (r e θ : ℝ) (n : ℕ) :=
  globalCut T P (width r e θ n) ∘ point T P F τ g z a r n

/-- Conversion of a width to a relative error. -/
theorem relative_width {e θ : ℝ} (hr : 0 < r) (he : 0 < e) (n : ℕ) :
    width r e θ n / r = Real.sqrt (e/r)*θ^n := by
  rw [width,Real.sqrt_mul hr.le,Real.sqrt_div he.le,div_mul_eq_mul_div]
  have hs := Real.sqrt_pos_of_pos hr
  field_simp
  ring_nf
  rw [Real.sq_sqrt hr.le,mul_comm]

end Flows.Billiards3D.Front.Guard
