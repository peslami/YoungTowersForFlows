import Flows.Billiards3D.Rotation.RotationInverse

/-! # The Hessian of the arrival time on the advanced plane -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

open Angular

variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h : ℝ}

/-- Duration and original curvature. -/
def jet (F : Plane) (ℓ : StdPair) (u : E2) : ℝ × End3 :=
  (arrival F ℓ (inv F ℓ u),ℓ.B (inv F ℓ u))

/-- Curvature transported to the plane. -/
def transport (x : ℝ × End3) := freeK x.1 x.2

/-- Compact domain for the transported curvature. -/
def jets (P : Params) (h : ℝ) : Set (ℝ × End3) :=
  (Icc 0 (2*h) ×ˢ closedBall 0 P.Z) ∩ {x | ∀ v, 0 ≤ ⟪v,x.2 v⟫}

/-- Uniform Lipschitz bound for the transported curvature. -/
theorem transport_bound (P : Params) (h : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ jets P h, ∀ y ∈ jets P h,
      ‖transport x - transport y‖ ≤ C*‖x-y‖ := by
  have hs : IsCompact (jets P h) := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  apply Reflection.bounded_variation hs
  intro x hx
  have hi : IsUnit (1+x.1 • x.2) :=
    (lift_res_bound (Y := (x.2 : Mat)) hx.1.1.1 hx.2).1
  exact (((Reflection.res_smooth hi).comp x (f := fun z : ℝ × End3 => 1 + z.1 • z.2)
    (by fun_prop)).mul (by fun_prop : ContDiffAt ℝ ∞ Prod.snd x)).of_le (by simp)

namespace Centered
variable (a : Centered P ℓ F h)
include a

/-- Admissible transported curvature. -/
theorem jet_mem (hu : u ∈ domain F ℓ) : jet F ℓ u ∈ jets P h := by
  have hx := (inv_mem hu).1
  obtain ⟨ht,ht'⟩ := a.flight hx
  refine ⟨⟨⟨ht.le,?_⟩,?_⟩,a.graph.B_nonneg' P.a_pos.le hx⟩
  · change arrival F ℓ (inv F ℓ u) ≤ 2*h
    linarith [(abs_le.mp ht').2]
  · exact (dist_zero_right _).le.trans (a.graph.norm_B_le hx)

/-- Derivative of the plane ray.
The original position variation is perpendicular to the velocity.
After projection this gives both the gradient and its derivative. -/
theorem deriv (hu : u ∈ domain F ℓ) (w : E2) :
    fderiv ℝ (delay F ℓ h) u w = ⟪grad F ℓ u,w⟫ ∧
    fderiv ℝ (ray F ℓ) u w = transport (jet F ℓ u) (F.E w) := by
  let g := ℓ.toStdGraph
  let z := inv F ℓ u
  let v := fderiv ℝ (inv F ℓ) u w
  have hx := (inv_mem hu).1
  have hd := a.graph.contDiffAt_of_mem hx
  have hi := ((a.inverse.2.2 u hu).differentiableAt one_ne_zero).hasFDerivAt
  have hp := (StdGraph.hasFDerivAt_vel hd).comp u hi
  have hg := (StdGraph.hasFDerivAt_pos hd).comp u hi
  have ht := ((a.smooth_plane hu).2.1.differentiableAt one_ne_zero).hasFDerivAt
  have hq : HasFDerivAt F.Q F.E.toContinuousLinearMap u :=
    F.E.toContinuousLinearMap.hasFDerivAt.const_add F.q
  have he : F.Q =ᶠ[𝓝 u] (ℓ.pos ∘ inv F ℓ) + (fun x => delay F ℓ h x+h) • (ℓ.vel ∘ inv F ℓ) := by
    filter_upwards [a.inverse.2.1.mem_nhds hu] with y hy
    have hh := a.point_eq (inv_mem hy).1
    rw [(inv_mem hy).2] at hh
    change F.Q y = ℓ.pos (inv F ℓ y)+(delay F ℓ h y+h) • ℓ.vel (inv F ℓ y)
    rw [delay,sub_add_cancel]
    exact hh
  have hd' := hq.unique ((hg.add ((ht.add_const h).smul hp)).congr_of_eventuallyEq he)
  have h₁ : F.E w = g.dpos z v + ((delay F ℓ h u+h) • g.dvel z v +
      fderiv ℝ (delay F ℓ h) u w • g.vel z) := DFunLike.congr_fun hd' w
  rw [delay,sub_add_cancel] at h₁
  constructor
  · rw [grad,dir,ContinuousLinearMap.adjoint_inner_left,LinearIsometry.coe_toContinuousLinearMap,
      real_inner_comm,h₁]
    change _ = ⟪_,g.vel z⟫
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      g.inner_dvel_vel,g.inner_dpos_vel,real_inner_self_eq_norm_sq,g.norm_vel]
    ring
  · change fderiv ℝ (ℓ.vel ∘ inv F ℓ) u w = _
    rw [hp.fderiv]
    let t := arrival F ℓ z
    have hi' := isUnit_one_add_smul (B := (g.B z : Mat)) (a.flight hx).1.le
      (a.graph.B_nonneg' P.a_pos.le hx)
    have he' : transport (jet F ℓ u) = liftMat (Uop t (g.B z : Mat)) := (lift_free _ _).symm
    rw [he']
    change g.dvel z v = Uop t (g.B z : Mat) (F.E w)
    rw [h₁,← add_assoc,map_add,map_smul,Uop_apply_of_eq_zero (g.B_vel z),smul_zero,add_zero]
    convert (Uop_apply_add hi' (g.dpos z v)).symm using 1 <;> simp [t,g,z,StdGraph.B_dpos]

end Centered

end Flows.Billiards3D.Front.Rotation
