import Flows.Billiards3D.Transport.PartsJacobian
import Flows.Billiards3D.Fronts.FrontCurvature

/-! # Area distortion on a free step -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

namespace Flight

/-- Auxiliary free state. -/
def state (W : StdGraph) (t : ℝ) (x : E2) : State :=
  ((-W.vel x,W.vel x,t,t),W.B x)

/-- Admissibility of the auxiliary state. -/
theorem mem (st : T.StarStep P ℓ t i z Ds) (hx : x ∈ Ds) :
    state ℓ.toStdGraph t x ∈ domain P := by
  have g := st.gen.graph
  have ht := st.step
  refine ⟨⟨⟨⟨?_,?_,⟨ht.le_t,ht.t_le⟩,ht.le_t,ht.t_le⟩,?_⟩,?_⟩,
    g.B_nonneg' P.a_pos.le (st.subset hx)⟩
  · simp [state,ℓ.norm_vel]
  · simp [state,ℓ.norm_vel]
  · exact (dist_zero_right (ℓ.B x)).le.trans (g.norm_B_le (st.subset hx))
  · simp [state,inner_neg_right,ℓ.norm_vel]

end Flight

/-- Frame with reversed exit normal for a free flight. -/
def freeFrame (T : Table) (ℓ : StdPair) (t : ℝ) (ξ x : E2) : Frame :=
  (Flight.state ℓ.toStdGraph t x,ℓ.rot e3,-T.imVel ℓ.toStdGraph t ξ)

/-- Log inverse area during free flight. -/
def freeLog (a : Frame) :=
  Real.log (axes a) - Real.log (exitAxis a) -
    Real.log (1 + a.1.1.2.2.1 • a.1.2 : End3).det

/-- Smooth dependence through the free flight. -/
theorem free_smooth {a : Frame} (ha : a ∈ frames P) : ContDiffAt ℝ ∞ freeLog a := by
  have h : (0:ℝ) < 1/2 := by norm_num
  have hu := (units (by norm_num : (0:ℝ)<1) ha.1.1.1).1
  exact ((axis_smooth.contDiffAt.log (h.trans_le ha.1.2).ne').sub
    (exit_smooth.contDiffAt.log (h.trans_le ha.2).ne')).sub
    ((smooth_logdet hu).comp a (f := fun z : Frame => 1 + z.1.1.2.2.1 • z.1.2) (by fun_prop))


/-- Recovery of the outgoing angle. -/
theorem free_exit (T : Table) (ℓ : StdPair) (t : ℝ) (ξ x : E2) :
    exitAxis (freeFrame T ℓ t ξ x) = ⟪T.imVel ℓ.toStdGraph t ξ,ℓ.vel x⟫ := by
  have h : reflect (-ℓ.vel x) (ℓ.vel x) = -ℓ.vel x := by
    rw [reflect,_root_.sub_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,inner_neg_left,real_inner_self_eq_norm_sq,ℓ.norm_vel]
    change ℓ.vel x - (2:ℝ) • (-(1:ℝ)^2) • (-ℓ.vel x) = -ℓ.vel x
    module
  change ⟪-T.imVel ℓ.toStdGraph t ξ,reflect (-ℓ.vel x) (ℓ.vel x)⟫ = _
  rw [h,inner_neg_neg]

/-- Exact free flight formula. -/
theorem free_log (st : T.StarStep P ℓ t i z Ds) (hξ : ξ ∈ Ds) (hx : x ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ) (hc : ∀ y ∈ Ds, ¬ T.ColBy (ℓ.phase y) t) :
    freeFrame T ℓ t ξ x ∈ frames P ∧ inverseLog T ℓ t R ξ x = freeLog (freeFrame T ℓ t ξ x) := by
  have h₁ : (7:ℝ)/8 < ℓ.N x := (st.gen.graph.smallLeaf P.a_pos.le).N_gt (st.subset hx)
  have h₂ := st.inner_imVel_ge hξ hx
  have h₃ := Flight.mem st hx
  have ha : axes (freeFrame T ℓ t ξ x) = ℓ.N x := ℓ.inner_rot_e3_vel x
  obtain ⟨he,hj⟩ := Table.jacobian_free st hξ hR hc hx
  constructor
  · refine ⟨⟨⟨h₃,?_,?_⟩,?_⟩,?_⟩
    · simp [freeFrame,norm_e3]
    · simp [freeFrame,st.norm_imVel hξ]
    · rw [mem_ofPred_eq,ha]
      linarith
    rw [mem_ofPred_eq,free_exit,← he]
    exact h₂
  have h₄ : 0 < ℓ.N x := by linarith
  have h₅ : 0 < ⟪T.imVel ℓ.toStdGraph t ξ,T.imVel ℓ.toStdGraph t x⟫ := by linarith
  have hu := (units (by norm_num : (0:ℝ)<1) h₃).1
  have h₆ : |LinearMap.det (1 + t • (ℓ.B x : Mat))| ≠ 0 :=
    abs_ne_zero.mpr ((LinearMap.isUnit_iff_isUnit_det _).mp (hu.map liftMat.symm)).ne_zero
  have h₇ := inv_ne_zero h₄.ne'
  rw [inverseLog,freeLog,ha,free_exit,← he,hj,Real.log_inv,
    Real.log_mul (mul_ne_zero h₇ h₅.ne') h₆,Real.log_mul h₇ h₅.ne',Real.log_abs,Real.log_inv]
  rw [show (1 + (freeFrame T ℓ t ξ x).1.1.2.2.1 • (freeFrame T ℓ t ξ x).1.2 : End3).det =
    LinearMap.det (1 + t • (ℓ.B x : Mat)) from rfl]
  ring

end Flows.Billiards3D.Front.Angular.Jacobian
