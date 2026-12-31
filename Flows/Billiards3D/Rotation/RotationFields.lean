import Flows.Billiards3D.Rotation.RotationLip

/-! # First derivatives as smooth functions of bounded plane data -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

/-- Plane data for the derivatives.
Slope, arrival time, Hessian, velocity, plane embedding and normal. -/
abbrev Data := E2 × ℝ × (E2 →L[ℝ] E2) × E3 × (E2 →L[ℝ] E3) × E3

/-- Velocity derivative. -/
def dp (x : Data) :=
  (x.2.2.2.2.1 + (fderiv ℝ altitude x.1).smulRight x.2.2.2.2.2).comp x.2.2.1

/-- Position derivative. -/
def dq (x : Data) :=
  x.2.2.2.2.1 - (x.2.1 • dp x + (innerSL ℝ x.1).smulRight x.2.2.2.1)

/-- Compact domain. -/
def box (U L : ℝ) : Set Data :=
  region ×ˢ closedBall 0 U ×ˢ closedBall 0 L ×ˢ closedBall 0 1 ×ˢ
    closedBall 0 1 ×ˢ closedBall 0 1

/-- Uniform derivative comparison. -/
theorem fields (U L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ box U L, ∀ y ∈ box U L,
      ‖(dq x,dp x,x.2.2.2.1) - (dq y,dp y,y.2.2.2.1)‖ ≤ C*‖x-y‖ := by
  have hs : IsCompact (box U L) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))
  apply Angular.Reflection.bounded_variation
    (f := fun x : Data => (dq x,dp x,x.2.2.2.1)) hs
  intro x hx
  have h : ContDiffAt ℝ 1 (fun y : Data => fderiv ℝ altitude y.1) x :=
    ((smooth_altitude hx.1).fderiv_right (by simp)).comp x contDiffAt_fst
  have hp : ContDiffAt ℝ 1 dp x :=
    (contDiffAt_snd.snd.snd.snd.fst.add
      (h.smulRight contDiffAt_snd.snd.snd.snd.snd)).clm_comp contDiffAt_snd.snd.fst
  have hq : ContDiffAt ℝ 1 dq x :=
    contDiffAt_snd.snd.snd.snd.fst.sub ((contDiffAt_snd.fst.smul hp).add
      (((innerSL ℝ).contDiff.contDiffAt.comp x contDiffAt_fst).smulRight contDiffAt_snd.snd.snd.fst))
  exact hq.prodMk (hp.prodMk contDiffAt_snd.snd.snd.fst)

/-- Data at an incoming plane point. -/
def data (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a u : E2) : Data :=
  (slope g a u,time τ z a u,fderiv ℝ g u,velocity F g a u,F.E.toContinuousLinearMap,F.N)

variable {U L : ℝ} {τ : E2 → ℝ} {g : E2 → E2} {a z u : E2}

/-- Membership in the compact domain. -/
theorem data_mem (F : Plane) (hs : slope g a u ∈ region) (ht : |time τ z a u| ≤ U)
    (hg : ‖fderiv ℝ g u‖ ≤ L) : data F τ g z a u ∈ box U L := by
  refine ⟨hs,?_,?_,?_,?_,?_⟩ <;> rw [mem_closedBall,dist_zero_right]
  · exact (Real.norm_eq_abs _).trans_le ht
  · exact hg
  · exact (unit F hs).1.le
  · exact F.E.norm_toContinuousLinearMap_le
  · exact F.unit.le

/-- Identification of the derivatives. -/
theorem data_eq (F : Plane) (hs : slope g a u ∈ region)
    (ht : HasFDerivAt τ (innerSL ℝ (g u)) u) (hg : DifferentiableAt ℝ g u) (z : E2) :
    dq (data F τ g z a u) = fderiv ℝ (front F τ g z a) u ∧
    dp (data F τ g z a u) = fderiv ℝ (velocity F g a) u := by
  have hp := (lift_deriv F hs).comp u (same_hessian hg a)
  have hq : HasFDerivAt F.Q F.E.toContinuousLinearMap u :=
    F.E.toContinuousLinearMap.hasFDerivAt.const_add F.q
  exact ⟨(hq.sub ((time_deriv ht z a).smul hp)).fderiv.symm,hp.fderiv.symm⟩

end Flows.Billiards3D.Front.Rotation
