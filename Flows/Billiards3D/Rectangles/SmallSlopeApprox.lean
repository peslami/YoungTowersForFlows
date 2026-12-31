import Flows.Billiards3D.Rectangles.SmallIdeal

/-! # SmallSlopeApprox -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Angles
variable {F : PairFrame} {z : Orbit T} (h : Angles F z)

variable (hT : T.FiniteHorizon) (d : Control T) {w u : Orbit T} {r t : ℝ} {J : Set ℤ}

/-- Compare the affine increment in the fixed
chart with either curvature graph. The position error and
the part of the velocity error due to the chart are quadratic. -/
theorem model_error (hs : Size d z C)
    (hw : Agree z w J) (hu : Agree z u J) (h₀ : (0:ℤ) ∈ J)
    (hwq : ‖dq z w 0‖ ≤ r) (huq : ‖dq z u 0‖ ≤ r)
    (hwv : ‖dv z w 0‖ ≤ r) (huv : ‖dv z u 0‖ ≤ r)
    {B : Op} (he : ‖dv w u 0 - B (transverse (z.v 0) (dq w u 0))‖ ≤ t) :
    ‖h.change (chord F w u) - model z B (dq w u 0)‖ ≤ 2*C*r^2 + t := by
  have ht := (norm_nonneg _).trans he
  obtain ⟨ha,hb⟩ := h.approximation hw hu h₀ hwq huq hwv huv
  have hd := hs.two
  have hr := hs.radial
  refine max_le ?_ ?_
  · refine ha.trans (le_trans ?_ (le_add_of_nonneg_right ht))
    rw [← mul_assoc]
    gcongr
  have hx := ((axis z).norm_project _).trans he
  rw [map_sub] at hx
  have hv : 2*r^2 ≤ 2*C*r^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hd]) (sq_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((axis z).project (dv w u 0)) _).trans
    (add_le_add (hb.trans hv) hx)

set_option maxHeartbeats 500000 in
/-- Split error. -/
theorem split_error (hs : Size d z C)
    (hw : Agree z w J) (hu : Agree z u J) (h₀ : (0:ℤ) ∈ J)
    (hwq : ‖dq z w 0‖ ≤ r) (huq : ‖dq z u 0‖ ≤ r)
    (hwv : ‖dv z w 0‖ ≤ r) (huv : ‖dv z u 0‖ ≤ r)
    {B : Op} (he : ‖dv w u 0 - B (transverse (z.v 0) (dq w u 0))‖ ≤ t) :
    ‖h.matrix hT d (chord F w u) -
      (Split.atCollision hT d (axis z) z).transform (model z B (dq w u 0))‖ ≤
        (1+C*(1+C))*(2*C*r^2 + t) := by
  have hc := hs.two
  rw [matrix,LinearEquiv.trans_apply,← map_sub]
  exact (Split.collision_bounds hT d (axis z) z (by linarith) hs.unstable_le hs.diameter _).1.trans
    (mul_le_mul_of_nonneg_left (h.model_error d hs hw hu h₀ hwq huq hwv huv he) (by positivity))

end Angles

end Flows.Billiards3D.Section
