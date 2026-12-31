import Flows.Billiards3D.Rectangles.SmallTangentBounds
import Flows.Billiards3D.Rectangles.SmallPairFrame

/-! # SmallAngles -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

/-- The reference frame and the two angles
required to read tangent vectors at collision zero. -/
structure Angles (F : PairFrame) (z : Orbit T) : Prop where
  radial : 1/2 < ⟪z.normal 0,F.q.v⟫
  velocity : 1/2 < ⟪z.v 0,F.v.v⟫

namespace Angles
variable {F : PairFrame} {z : Orbit T}

/-- Both local graph denominators are bounded
away from zero by the cap inequalities. -/
theorem of_cap (h : (z.radial 0 + F.o,z.v 0) ∈ F.cap) : Angles F z := by
  obtain ⟨⟨ha,hb,_⟩,hc,_⟩ := h
  change F.r / 2 < ⟪F.q.v,z.radial 0 + F.o - F.o⟫ at ha
  change ‖z.radial 0 + F.o - F.o‖ = F.r at hc
  rw [add_sub_cancel_right,z.radial_norm] at hc
  rw [add_sub_cancel_right,← hc] at ha
  constructor
  · rw [Orbit.normal,real_inner_smul_left,real_inner_comm,← div_eq_inv_mul,
      lt_div_iff₀ (z.radius_pos _)]
    linarith
  rw [real_inner_comm]
  exact hb

variable (h : Angles F z)

/-- Axis. -/
def axis (z : Orbit T) := Frame.make (z.v 0) (z.v_unit _)

/-- Angle. -/
theorem angle : ⟪z.normal 0,(axis z).v⟫ = z.cosine 0 :=
  real_inner_comm _ _

/-- Unit. -/
theorem unit : ⟪z.v 0,(axis z).v⟫ = 1 := by
  change ⟪z.v 0,z.v 0⟫ = 1
  rw [real_inner_self_eq_norm_sq,z.v_unit,one_pow]

include h

/-- Q ne. -/
theorem q_ne : ⟪z.normal 0,F.q.v⟫ ≠ 0 := (lt_trans (by norm_num) h.radial).ne'
/-- V ne. -/
theorem v_ne : ⟪z.v 0,F.v.v⟫ ≠ 0 := (lt_trans (by norm_num) h.velocity).ne'

/-- Q bound. -/
theorem q_bound : |⟪z.normal 0,F.q.v⟫|⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ (abs_pos.mpr h.q_ne)]
  linarith [h.radial,le_abs_self ⟪z.normal 0,F.q.v⟫]

/-- V bound. -/
theorem v_bound : |⟪z.v 0,F.v.v⟫|⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ (abs_pos.mpr h.v_ne)]
  linarith [h.velocity,le_abs_self ⟪z.v 0,F.v.v⟫]

/-- Convert both chart increments into
coordinates in the plane normal to the current velocity. -/
def change : Coordinates ≃ₗ[ℝ] Coordinates :=
  (F.q.changePlane (axis z) h.q_ne ((angle (z := z)).trans_ne (z.cosine_pos 0).ne')).prodCongr
    (F.v.changePlane (axis z) h.v_ne ((unit (z := z)).trans_ne one_ne_zero))

end Angles

end Flows.Billiards3D.Section
