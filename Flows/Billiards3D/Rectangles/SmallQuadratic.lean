import Flows.Billiards3D.Rectangles.SmallAngleBound
import Flows.Billiards3D.Rectangles.CircuitArea

/-! # SmallQuadratic -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Angles
variable {F : PairFrame} {z : Orbit T} (h : Angles F z)

variable {u w : Orbit T} {r : ℝ} {A : Set ℤ}

/-- The normal component of a position chord is
quadratic in the distance from the center of the small cube. -/
theorem normal_error (ha : Agree z w A) (hb : Agree z u A) (h₀ : (0:ℤ) ∈ A)
    (hw : ‖dq z w 0‖ ≤ r) (hu : ‖dq z u 0‖ ≤ r) :
    |⟪z.normal 0,dq w u 0⟫| ≤ (z.radius 0)⁻¹ * r^2 := by
  have he : dq w u 0 = dq z u 0 - dq z w 0 := by
    unfold dq
    abel
  have hp := z.radius_pos 0
  have hq := ha.chord h₀
  have hv := hb.chord h₀
  have hx := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hy := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [he,real_inner_comm,inner_sub_left,← div_eq_inv_mul,le_div_iff₀' hp,← abs_of_pos hp,← abs_mul,abs_le]
  constructor <;> nlinarith only [hq,hv,hx,hy,sq_nonneg ‖dq z w 0‖,sq_nonneg ‖dq z u 0‖]

/-- Chord. -/
def chord (F : PairFrame) (w u : Orbit T) : Coordinates :=
  (F.q.project (dq w u 0),F.v.project (dv w u 0))

/-- Approximation. -/
theorem approximation (ha : Agree z w A) (hb : Agree z u A) (h₀ : (0:ℤ) ∈ A)
    (hw : ‖dq z w 0‖ ≤ r) (hu : ‖dq z u 0‖ ≤ r)
    (hw' : ‖dv z w 0‖ ≤ r) (hu' : ‖dv z u 0‖ ≤ r) :
    ‖(h.change (chord F w u)).1 - (axis z).project (dq w u 0)‖ ≤
      2*((z.radius 0)⁻¹*r^2) ∧
    ‖(h.change (chord F w u)).2 - (axis z).project (dv w u 0)‖ ≤ 2*r^2 := by
  unfold change chord
  rw [LinearEquiv.prodCongr_apply]
  exact ⟨(Frame.change_error _ _ _ _ h.q_bound _).trans
    (mul_le_mul_of_nonneg_left (normal_error ha hb h₀ hw hu) (by norm_num)),
    (Frame.change_error _ _ _ _ h.v_bound _).trans
    (mul_le_mul_of_nonneg_left (Circuit.longitudinal hw' hu') (by norm_num))⟩

end Angles

end Flows.Billiards3D.Section
