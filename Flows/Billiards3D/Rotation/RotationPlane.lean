import Flows.Billiards3D.Transport.AngularCoefficients

/-! # Orthogonal coordinates on a transverse plane -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

/-- Plane. -/
structure Plane where
  q : E3
  E : E2 →ₗᵢ[ℝ] E3
  N : E3
  unit : ‖N‖ = 1
  perp : ∀ v, ⟪E v,N⟫ = 0
  span : ∀ v, ⟪v,N⟫ = 0 → E (E.toContinuousLinearMap.adjoint v) = v

/-- Q. -/
def Plane.Q (F : Plane) (u : E2) := F.q + F.E u

variable {v : E2} {p : E3}
/-- Dir. -/
def dir (F : Plane) := F.E.toContinuousLinearMap.adjoint

/-- Project le. -/
theorem project_le (F : Plane) (x y : E3) : ‖dir F x-dir F y‖ ≤ ‖x-y‖ := by
  rw [← map_sub]
  refine ((dir F).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [dir,ContinuousLinearMap.adjoint.norm_map]
  exact F.E.norm_toContinuousLinearMap_le

/-- Decompose. -/
theorem decompose (F : Plane) (p : E3) : p = F.E (dir F p) + ⟪p,F.N⟫ • F.N := by
  have hz : dir F F.N = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [dir,ContinuousLinearMap.adjoint_inner_left,inner_zero_left,real_inner_comm]
    exact F.perp w
  have h := F.span (p-⟪p,F.N⟫ • F.N) (by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,F.unit]; ring)
  change F.E (dir F _) = _ at h
  rw [map_sub,map_smul,hz,smul_zero,sub_zero] at h
  rw [h,sub_add_cancel]

/-- Direction inverse. -/
theorem direction_inverse (F : Plane) {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ap : 1/2 ≤ ⟪p,F.N⟫) (aq : 1/2 ≤ ⟪q,F.N⟫) :
    ‖p-q‖ ≤ 3*‖dir F p-dir F q‖ := by
  have h : ⟪p-q,p+q⟫ = 0 := by
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hp,hq,real_inner_comm p q]; ring
  have e : p-q = F.E (dir F p-dir F q) + (⟪p,F.N⟫-⟪q,F.N⟫) • F.N := by
    simpa only [map_sub,inner_sub_left] using decompose F (p-q)
  rw [e,inner_add_left,real_inner_smul_left,inner_add_right F.N,real_inner_comm p F.N,
    real_inner_comm q F.N] at h
  have hd := abs_real_inner_le_norm (F.E (dir F p-dir F q)) (p+q)
  rw [F.E.norm_map,eq_neg_of_add_eq_zero_left h,abs_neg,abs_mul,abs_of_pos
    (show 0 < ⟪p,F.N⟫+⟪q,F.N⟫ by linarith)] at hd
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [F.E.norm_map,norm_smul,F.unit,Real.norm_eq_abs]
  nlinarith [norm_add_le p q,abs_nonneg (⟪p,F.N⟫-⟪q,F.N⟫),norm_nonneg (dir F p-dir F q)]

/-- Altitude. -/
def altitude (v : E2) := Real.sqrt (1-⟪v,v⟫)
/-- Lift. -/
def lift (F : Plane) (v : E2) := F.E v + altitude v • F.N

/-- Orthogonal. -/
theorem orthogonal (F : Plane) (v : E2) (r : ℝ) :
    ‖F.E v + r • F.N‖^2 = ‖v‖^2+r^2 := by
  rw [norm_add_sq_real,F.E.norm_map,norm_smul,Real.norm_eq_abs,F.unit,mul_one,sq_abs,
    real_inner_smul_right,F.perp]
  ring

/-- Project lift. -/
theorem project_lift (F : Plane) (v : E2) : dir F (lift F v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [dir,ContinuousLinearMap.adjoint_inner_left,lift,inner_add_left,real_inner_smul_left]
  change ⟪F.E v,F.E w⟫ + altitude v * ⟪F.N,F.E w⟫ = _
  rw [real_inner_comm (F.E w) F.N,F.perp,F.E.inner_map_map,mul_zero,add_zero]

/-- Lift project. -/
theorem lift_project (F : Plane) (hp : ‖p‖ = 1) (ha : 0 ≤ ⟪p,F.N⟫) :
    lift F (dir F p) = p := by
  have h := orthogonal F (dir F p) ⟪p,F.N⟫
  rw [← decompose,hp] at h
  rw [lift,altitude,real_inner_self_eq_norm_sq,
    show 1-‖dir F p‖^2 = ⟪p,F.N⟫^2 by linarith,Real.sqrt_sq ha,← decompose]

/-- Region. -/
def region := closedBall (0:E2) (3/4)
/-- Safe. -/
theorem safe (hv : v ∈ region) : 1/4 ≤ 1-⟪v,v⟫ := by
  rw [region,mem_closedBall,dist_zero_right] at hv
  rw [real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg v]

/-- Unit. -/
theorem unit (F : Plane) (hv : v ∈ region) :
    ‖lift F v‖ = 1 ∧ 1/2 ≤ ⟪lift F v,F.N⟫ := by
  have hs := safe hv
  have hh := Real.sq_sqrt (show 0 ≤ 1-⟪v,v⟫ by linarith)
  have hp := Real.sqrt_nonneg (1-⟪v,v⟫)
  change altitude v ^ 2 = _ at hh
  change 0 ≤ altitude v at hp
  constructor
  · have h := orthogonal F v (altitude v)
    rw [hh,real_inner_self_eq_norm_sq] at h
    unfold lift
    nlinarith [norm_nonneg (F.E v+altitude v • F.N)]
  · rw [lift,inner_add_left,F.perp,real_inner_smul_left,real_inner_self_eq_norm_sq,F.unit]
    nlinarith

/-- Smooth altitude. -/
theorem smooth_altitude (hv : v ∈ region) : ContDiffAt ℝ ∞ altitude v :=
  (show ContDiffAt ℝ ∞ (fun w : E2 => 1-⟪w,w⟫) v from
    contDiffAt_const.sub (contDiffAt_id.inner ℝ contDiffAt_id)).sqrt
    (show 1-⟪v,v⟫ ≠ 0 by linarith [safe hv])

/-- Lift deriv. -/
theorem lift_deriv (F : Plane) (hv : v ∈ region) :
    HasFDerivAt (lift F)
      (F.E.toContinuousLinearMap + (fderiv ℝ altitude v).smulRight F.N) v :=
  F.E.toContinuousLinearMap.hasFDerivAt.add
    (((smooth_altitude hv).differentiableAt (by simp)).hasFDerivAt.smul_const F.N)

/-- Uniform altitude. -/
theorem uniform_altitude :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ region, ‖fderiv ℝ altitude v‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ altitude) v‖ ≤ M :=
  Angular.Reflection.compact_bound (f := fderiv ℝ altitude) (show IsCompact region from isCompact_closedBall _ _)
    (fun _ hv => (smooth_altitude hv).fderiv_right (by simp))

end Flows.Billiards3D.Front.Rotation
