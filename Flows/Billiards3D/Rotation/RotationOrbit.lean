import Flows.Billiards3D.Transport.GuardPoint

/-! # The arrival times of the rotated trajectories -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}

/-- Arrival time before the time translation.
Index zero records the arrival at the plane. Each later index records
the time on the shifted section, one section offset after impact. -/
def arrivalAt (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a u : E2) : ℕ → ℝ
  | 0 => time τ z a u
  | n+1 => arrivalAt T P F τ g z a u n + T.tau1 (state T P F τ g z a u n) + P.sf

/-- Initial clock at the plane. -/
theorem arrivalAt_zero : arrivalAt T P F τ g z a u 0 = time τ z a u := rfl

/-- The two times on consecutive sections. -/
theorem arrivalAt_succ (n : ℕ) :
    arrivalAt T P F τ g z a u (n+1) =
      arrivalAt T P F τ g z a u n + T.tau1 (state T P F τ g z a u n) + P.sf := rfl

/-- Measurability in position and tilt.
Off the parameter set the clock is evaluated at the center at zero tilt. -/
theorem arrivalAt_meas (hd : r ≤ d) (hs : Regular (ball z d) τ g L) (n : ℕ) :
    Measurable fun p => arrivalAt T P F τ g z
      ((diskCoord z r p).2 • a) (diskCoord z r p).1 n := by
  induction n with
  | zero =>
    have ht : Measurable (fun p => τ (diskCoord z r p).1) :=
      diskCoord_comp _ _ fun _ hx => (hs.smooth _ (ball_subset_ball hd hx)).2.continuousAt
    have hy := diskCoord_meas z r
    exact ht.add ((hy.snd.smul measurable_const).inner (hy.fst.sub measurable_const))
  | succ n ih =>
    exact (ih.add (measurable_tau1.comp (point_meas hd hs n))).add measurable_const

/-- Uniform minimum increase.
The section offset suffices even for the first flight from the plane. -/
theorem arrivalAt_lower (n : ℕ) :
    n * P.sf + time τ z a u ≤ arrivalAt T P F τ g z a u n := by
  induction n with
  | zero => simp [arrivalAt_zero]
  | succ n ih =>
    rw [arrivalAt_succ,Nat.cast_succ]
    linarith [T.tau1_nonneg (state T P F τ g z a u n)]

/-- The plane lies within the clear segment. -/
theorem Incoming.time_le {i : Fin T.k} {w : Fin 3 → ℤ} (hi : Incoming T P h L F τ g z d i w)
    (hr : room P h) (hd : d ≤ 1) (ha : ‖a‖ ≤ P.sf/2) (hu : u ∈ ball z d) :
    |time τ z a u| ≤ P.sf := by
  have hv : ‖u-z‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hu).le.trans hd
  have hw := (abs_real_inner_le_norm a (u-z)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)
  exact (abs_add_le _ _).trans (by linarith [hi.early u hu,hr.2.1,P.sf_pos])

end Flows.Billiards3D.Front.Rotation
