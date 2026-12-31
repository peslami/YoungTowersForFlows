import Flows.Billiards3D.Rotation.SweepShifted

/-! # Recovery of plane points, tilts and time offsets -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}


local notation "X" => E3 × E3
variable (F : Plane)

/-- Reconstruct the position from the foot. -/
theorem recover_line {q p : E3} (hp : 0 < ⟪p,F.N⟫) :
    F.Q (foot F q p)+signed F q p • p = q := by
  have h : ⟪q-F.q-signed F q p • p,F.N⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,signed,div_mul_cancel₀ _ hp.ne',sub_self]
  rw [Plane.Q,foot,dir,F.span _ h]
  abel

/-- Every active state lies on a short segment from a rotated front. -/
theorem recover_state (hk : IncomingWeight z δ e B k) {x : X}
    (hx : raw F (shifted τ g z k) x ≠ 0) :
    ∃ u ∈ ball z δ, ∃ a, ‖a‖ ≤ e ∧ ∃ t : ℝ, |t| ≤ δ ∧
      x = (front F τ g z a u - t • velocity F g a u,velocity F g a u) := by
  unfold raw at hx
  split at hx
  next h =>
    let u := foot F x.1 x.2
    let a := dir F x.2-g u
    let t := -time τ z a u-signed F x.1 x.2
    obtain ⟨hu,ha,ht⟩ := hk.support u a t hx
    have hv : velocity F g a u = x.2 := by
      rw [velocity,slope,show g u+a = dir F x.2 by unfold a; abel,lift_project F h.1 h.2.le]
    refine ⟨u,hu,a,ha,t,ht,Prod.ext ?_ hv.symm⟩
    change x.1 = front F τ g z a u - t • velocity F g a u
    rw [front,hv]
    exact (recover_line F h.2).symm.trans (by unfold t u; module)
  next => exact (hx rfl).elim

/-- Recovery of the tilt and time density on the open hemisphere. -/
theorem raw_line (τ : E2 → ℝ) (g : E2 → E2) (z : E2) (k : E2 → E2 → ℝ → ℝ)
    {v : E2} (hv : v ∈ ball (0:E2) 1) (s : ℝ) (u : E2) :
    raw F (shifted τ g z k) (F.Q u+s • lift F v,lift F v) =
      k u (v-g u) (-time τ z (v-g u) u-s) := by
  have hu : ‖lift F v‖ = 1 := by
    rw [lift,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,orthogonal,altitude,
      real_inner_self_eq_norm_sq,Real.sq_sqrt]
    · ring
    · rw [mem_ball,dist_zero_right] at hv
      nlinarith [norm_nonneg v]
  have hn : 0 < ⟪lift F v,F.N⟫ := by
    rw [lift,inner_add_left,F.perp,real_inner_smul_left,real_inner_self_eq_norm_sq,F.unit,
      altitude,real_inner_self_eq_norm_sq]
    rw [mem_ball,dist_zero_right] at hv
    simpa using Real.sqrt_pos.2 (show 0 < 1 - ‖v‖^2 by nlinarith [norm_nonneg v])
  obtain ⟨hs,he⟩ := invert F hv u s
  simp only [raw,hu,hn,true_and,ite_true,shifted,hs,he,project_lift]

end Flows.Billiards3D.Front.Rotation
