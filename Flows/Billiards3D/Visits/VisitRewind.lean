import Flows.Billiards3D.Visits.VisitStep
import Flows.Billiards3D.Geometry.Reverse

/-! # VisitRewind -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {w u : Orbit T} {i : ℤ} {δ s D : ℝ}

/-- Reversing a closed flight preserves its distance from
each other ball, with the two endpoints interchanged. -/
theorem Far.reverse (h : w.Far (-i-1) s) : w.rev.Far i s := by
  intro b hb hc t ht
  rw [ball_rev] at hb hc
  rw [show -(i+1) = -i-1 by omega] at hc
  rw [length_rev] at ht
  have hq := h b hc (by rw [sub_add_cancel]; exact hb) (w.length (-i-1)-t)
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  change T.radius b.1 + s ≤ ‖w.q (-i-1) + (w.length (-i-1)-t) • w.v (-i-1) -
    T.ctr b.1 b.2‖ at hq
  change T.radius b.1 + s ≤ ‖w.rev.q i + t • w.rev.v i - T.ctr b.1 b.2‖
  have he := w.flight (-i-1)
  rw [sub_add_cancel] at he
  rw [show w.rev.q i = w.q (-i) from rfl,he,v_rev,smul_neg,add_assoc,← sub_eq_add_neg,
    ← sub_smul]
  exact hq

/-- At the central contact the reflected incoming velocity
is controlled by the same lifted distance, uniformly over all angles. -/
theorem Uniform.reversed (H : Uniform T δ D) (hb : w.ball 0 = u.ball 0) :
    separation w.rev u.rev 0 ≤ 5*D*separation w u 0 := by
  have h₀ : w.rev.ball (-1+1) = u.rev.ball (-1+1) := by
    rw [ball_rev,ball_rev,neg_add_cancel,neg_zero,hb]
  have h := velocity_gap h₀
  have hx (z : Orbit T) : z.rev.q 0 = z.q 0 := by
    change z.q (-0) = _
    rw [neg_zero]
  have hv (z : Orbit T) : z.rev.v (-1) = -z.v 0 := by rw [v_rev,neg_neg,sub_self]
  rw [neg_add_cancel,hv,hv,neg_sub_neg,norm_sub_rev (w.v 0),hx,hx] at h
  have hr : (w.rev.radius 0)⁻¹ ≤ D := H.radii _
  rw [separation,separation,hx,hx]
  linarith only [h,mul_le_mul_of_nonneg_right hr (norm_nonneg (u.q 0-w.q 0)),
    le_mul_of_one_le_left (norm_nonneg (u.q 0-w.q 0)) H.one,
    le_mul_of_one_le_left (norm_nonneg (u.v 0-w.v 0)) H.one,norm_nonneg (u.v 0-w.v 0)]

end Flows.Billiards3D.Section.Orbit
