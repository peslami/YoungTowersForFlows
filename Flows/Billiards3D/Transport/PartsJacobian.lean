import Flows.Billiards3D.Transport.PartsFrame

/-! # Separation of the incidence cosine on a collision chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {x : E2} {W : StdGraph}

/-- Collision data on a parent graph. -/
def data (T : Table) (W : StdGraph) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (x : E2) : State :=
  ((T.nAt W i z x,W.vel x,T.tauAt W i z x,t-T.tauAt W i z x),W.B x)

/-- Membership in the compact data set. -/
theorem member (g : P.IsGraph P.a W) (h : T.ColPt P.toTableConst W t i z x) :
    data T W t i z x ∈ domain P := by
  refine ⟨⟨⟨⟨?_,?_,⟨h.le_tau,?_⟩,h.le_s,?_⟩,?_⟩,neg_nonneg.mpr h.inner_neg.le⟩,
    g.B_nonneg' P.a_pos.le h.mem⟩
  · simpa only [data,Metric.mem_sphere,dist_zero_right] using h.norm_n
  · simpa only [data,Metric.mem_sphere,dist_zero_right] using W.norm_vel x
  · exact (sub_nonneg.mp h.s_nonneg).trans h.t_le
  · exact (sub_le_self t h.tau_nonneg).trans h.t_le
  · exact (dist_zero_right (W.B x)).le.trans (g.norm_B_le h.mem)
/-- Agreement of reflected velocities. -/
theorem reflected (h : T.ColPt P.toTableConst W t i z x) :
    vel (data T W t i z x) = T.imVel W t x := by
  rw [vel,reflect_eq,h.imVel_eq]
  rfl

variable {ξ : E2}

/-- Frame at a collision. -/
def chart (T : Table) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (ξ x : E2) : Frame :=
  (data T ℓ.toStdGraph t i z x,ℓ.rot e3,T.imVel ℓ.toStdGraph t ξ)

/-- Admissible frame on each collision chart. -/
theorem chart_mem (st : T.StarStep P ℓ t i z Ds) (hξ : ξ ∈ Ds) (hx : x ∈ Ds)
    (hc : T.ColPt P.toTableConst ℓ.toStdGraph t i z x) :
    chart T ℓ t i z ξ x ∈ frames P := by
  have hg := st.gen.graph
  refine ⟨⟨⟨member hg hc,?_,?_⟩,?_⟩,?_⟩
  · simp [chart,norm_e3]
  · simp [chart,st.norm_imVel hξ]
  · rw [mem_ofPred_eq,show axes (chart T ℓ t i z ξ x) = ℓ.N x from ℓ.inner_rot_e3_vel x]
    linarith [(hg.smallLeaf P.a_pos.le).N_gt (st.subset hx)]
  rw [mem_ofPred_eq,exitAxis,chart]
  simp only [reflected hc]
  exact st.inner_imVel_ge hξ hx

variable {ξ : E2} {R : E3 ≃ₗᵢ[ℝ] E3}

/-- Logarithm of the inverse chart Jacobian. -/
def inverseLog (T : Table) (ℓ : StdPair) (t : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ x : E2) :=
  Real.log |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ) x).det|⁻¹

/-- Transport of the incoming curvature. -/
theorem pre_eq (T : Table) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (x : E2) :
    (pre (data T ℓ.toStdGraph t i z x) : Mat) = T.curvX ℓ.toStdGraph i z x :=
  congrArg (fun A : End3 => (A : Mat))
    (lift_free (T.tauAt ℓ.toStdGraph i z x) (ℓ.B x : Mat)).symm

/-- Tangency denominator in the determinant formula. -/
theorem tang_eq (T : Table) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (x : E2) :
    denominator (T.radius i)⁻¹ (data T ℓ.toStdGraph t i z x) =
    tangFac (T.radius i)⁻¹ (T.nAt ℓ.toStdGraph i z x) (ℓ.vel x)
      (t - T.tauAt ℓ.toStdGraph i z x) (T.curvX ℓ.toStdGraph i z x) := by
  rw [den_eq,pre_eq,denom,tangFac]
  rw [mul_right_comm (2:ℝ)]
  rfl

/-- Exact separation of the singular incidence factor. -/
theorem collision_log (st : T.StarStep P ℓ t i z Ds) (hξ : ξ ∈ Ds) (hx : x ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ) (hc : ∀ y ∈ Ds, T.ColBy (ℓ.phase y) t) :
    inverseLog T ℓ t R ξ x = Real.log (T.cosAt ℓ.toStdGraph i z x) +
      regLog (T.radius i)⁻¹ (chart T ℓ t i z ξ x) := by
  have hcb : ∃ w ∈ Ds, T.ColBy (ℓ.phase w) t := ⟨x,hx,hc x hx⟩
  have h := st.colPt_all hcb x hx
  let y := data T ℓ.toStdGraph t i z x
  let a := (T.radius i)⁻¹
  have h1 : (7:ℝ)/8 < ℓ.N x := (st.gen.graph.smallLeaf P.a_pos.le).N_gt (st.subset hx)
  have h2 := st.inner_imVel_ge hξ hx
  obtain ⟨hu,hv,hd⟩ := units (inv_pos.mpr (T.radius_pos i)) (member st.gen.graph h)
  have h3 : (1 + y.1.2.2.1 • y.2 : End3).det ≠ 0 :=
    ((LinearMap.isUnit_iff_isUnit_det _).mp (hu.map liftMat.symm)).ne_zero
  have h4 : (1 + y.1.2.2.2 • regular a y : End3).det ≠ 0 :=
    ((LinearMap.isUnit_iff_isUnit_det _).mp (hv.map liftMat.symm)).ne_zero
  have h5 : (1 + y.1.2.2.2 • regular a y : End3).det =
      LinearMap.det (1 + (t - T.tauAt ℓ.toStdGraph i z x) • T.curvT0 ℓ.toStdGraph i z x) := by
    rw [regular_eq,show (pre y : Mat) = _ from pre_eq T ℓ t i z x]
    rfl
  have h6 := Table.jacobian_collision st hξ hR hcb hx
  rw [← tang_eq T ℓ t i z x,← h5] at h6
  have h7 : 0 < ℓ.N x := by linarith
  have h8 : 0 < ⟪T.imVel ℓ.toStdGraph t ξ,T.imVel ℓ.toStdGraph t x⟫ := by linarith
  have h9 : |LinearMap.det (1 + T.tauAt ℓ.toStdGraph i z x • (ℓ.B x : Mat))| ≠ 0 :=
    abs_ne_zero.mpr h3
  have h10 := abs_ne_zero.mpr h4
  have h11 := mul_ne_zero (inv_ne_zero h7.ne') h8.ne'
  have h12 := mul_ne_zero h11 h9
  have h13 := mul_ne_zero h12 h10
  have h14 := (eq_div_iff h.cos_pos.ne').mpr ((mul_comm _ _).trans h6)
  rw [inverseLog,h14,Real.log_inv,Real.log_div (mul_ne_zero h13 hd.ne') h.cos_pos.ne',
    Real.log_mul h13 hd.ne',Real.log_mul h12 h10,Real.log_mul h11 h9,
    Real.log_mul (inv_ne_zero h7.ne') h8.ne',Real.log_inv,Real.log_abs,Real.log_abs]
  have he : exitAxis (chart T ℓ t i z ξ x) = ⟪T.imVel ℓ.toStdGraph t ξ,T.imVel ℓ.toStdGraph t x⟫ :=
    congrArg (inner ℝ (T.imVel ℓ.toStdGraph t ξ)) (reflected h)
  rw [regLog,he,show axes (chart T ℓ t i z ξ x) = ℓ.N x from ℓ.inner_rot_e3_vel x,logCore]
  change -(-Real.log _ + Real.log _ + Real.log (1+y.1.2.2.1 • y.2 : End3).det +
    Real.log (1+y.1.2.2.2 • regular a y : End3).det + Real.log (denominator a y) -
    Real.log _) = Real.log _ + (Real.log _ - Real.log _ - logCore a y)
  rw [logCore]
  ring

end Flows.Billiards3D.Front.Angular.Jacobian
