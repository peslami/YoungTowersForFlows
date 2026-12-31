import Flows.Billiards3D.Rotation.RotationResult

/-! # The plane tangent at the advanced center -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h : ℝ}

/-- Orthonormal tangent-plane coordinates. -/
theorem plane_at (q p : E3) (hp : ‖p‖ = 1) : ∃ F : Plane, F.q = q ∧ F.N = p := by
  obtain ⟨R,rfl⟩ := exists_rot hp
  let E := R.toLinearIsometry.comp inclE
  refine ⟨⟨q,E,R e3,hp,fun v => ?_,?_⟩,rfl,rfl⟩
  · change ⟪R (inclE v),R e3⟫ = 0
    rw [R.inner_map_map,real_inner_comm,inner_e3_inclE]
  intro v h
  obtain ⟨y,rfl⟩ := R.surjective v
  rw [R.inner_map_map,real_inner_comm,inner_e3] at h
  have he := inclE_projE_add y
  rw [h,zero_smul,add_zero] at he
  have hv : R y = E (projE y) := congrArg R he.symm
  rw [hv]
  exact congrArg E (DFunLike.congr_fun E.adjoint_comp_self (projE y))

/-- Arrival time counted from the original leaf. -/
def arrival (F : Plane) (ℓ : StdPair) (u : E2) :=
  ⟪F.q-ℓ.pos u,F.N⟫ / ⟪ℓ.vel u,F.N⟫

/-- Point of arrival. -/
def point (F : Plane) (ℓ : StdPair) (u : E2) :=
  ℓ.pos u + arrival F ℓ u • ℓ.vel u

/-- Projection to coordinates on the tangent plane. -/
def project (F : Plane) (ℓ : StdPair) (u : E2) :=
  F.E.toContinuousLinearMap.adjoint (point F ℓ u - F.q)

/-- Plane at the center after an advance. -/
structure Centered (P : Params) (ℓ : StdPair) (F : Plane) (h : ℝ) : Prop where
  graph : P.IsGraph P.a ℓ.toStdGraph
  normal : F.N = ℓ.vel 0
  origin : F.q = ℓ.pos 0 + h • F.N
  small : P.δ ≤ h/8

namespace Centered
variable (a : Centered P ℓ F h)
include a

/-- Small angle with the plane normal. -/
theorem angle (hu : u ∈ ℓ.D) : 7/8 ≤ ⟪ℓ.vel u,F.N⟫ ∧ ‖dir F (ℓ.vel u)‖ ≤ 1/2 := by
  have h : ‖ℓ.vel u-F.N‖ < 1/8 := a.normal.symm ▸
    (a.graph.smallLeaf P.a_pos.le).norm_vel_sub_zero_lt hu
  have h₁ := abs_real_inner_le_norm (ℓ.vel u-F.N) F.N
  rw [inner_sub_left,real_inner_self_eq_norm_sq,F.unit] at h₁
  have hz : dir F F.N = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [dir,ContinuousLinearMap.adjoint_inner_left,inner_zero_left,real_inner_comm]
    exact F.perp w
  have h₂ := project_le F (ℓ.vel u) F.N
  rw [hz,sub_zero] at h₂
  exact ⟨by linarith [(abs_le.mp h₁).1],by linarith⟩

/-- Positive flight and short arrival from the advanced front. -/
theorem flight (hu : u ∈ ℓ.D) :
    0 < arrival F ℓ u ∧ |arrival F ℓ u-h| ≤ h/2 := by
  have hh : 0 < h := by linarith [a.small,P.δ_pos]
  have hp := (a.angle hu).1
  have hp' : ⟪ℓ.vel u,F.N⟫ ≤ 1 :=
    (real_inner_le_norm _ _).trans (by rw [ℓ.norm_vel,F.unit,mul_one])
  have h₁ := abs_real_inner_le_norm (ℓ.pos 0-ℓ.pos u) F.N
  rw [norm_sub_rev,F.unit,mul_one] at h₁
  have h₂ : ‖ℓ.pos u-ℓ.pos 0‖ < P.δ := by rw [(a.graph.smallLeaf P.a_pos.le).pos_zero]; exact a.graph.dist_lt hu
  have h₃ : ⟪F.q-ℓ.pos u,F.N⟫ = ⟪ℓ.pos 0-ℓ.pos u,F.N⟫+h := by
    rw [a.origin,add_sub_right_comm,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,F.unit]; ring
  have hx : h/2 ≤ arrival F ℓ u := by
    rw [arrival,le_div_iff₀ (by linarith : 0 < ⟪ℓ.vel u,F.N⟫)]
    linarith [(abs_le.mp h₁).1,a.small,mul_le_mul_of_nonneg_left hp' hh.le]
  have hy : arrival F ℓ u ≤ 3*h/2 := by
    rw [arrival,div_le_iff₀ (by linarith : 0 < ⟪ℓ.vel u,F.N⟫)]
    linarith [(abs_le.mp h₁).2,a.small,mul_le_mul_of_nonneg_left hp hh.le]
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Point on the plane. -/
theorem point_eq (hu : u ∈ ℓ.D) : F.Q (project F ℓ u) = point F ℓ u := by
  have hp : 0 < ⟪ℓ.vel u,F.N⟫ := by linarith [(a.angle hu).1]
  rw [Plane.Q,project,F.span,add_sub_cancel]
  rw [point,inner_sub_left,inner_add_left,real_inner_smul_left,arrival,
    div_mul_cancel₀ _ hp.ne',inner_sub_left]
  ring

/-- Regularity of the projection. -/
theorem smooth (hu : u ∈ ℓ.D) :
    ContDiffAt ℝ 1 (arrival F ℓ) u ∧ ContDiffAt ℝ 1 (project F ℓ) u := by
  have hm := StdGraph.contDiffAt_phase (a.graph.contDiffAt_of_mem hu)
  have hp : ContDiffAt ℝ 1 ℓ.pos u := hm.fst
  have hv : ContDiffAt ℝ 1 ℓ.vel u := hm.snd
  have hn : ⟪ℓ.vel u,F.N⟫ ≠ 0 := by linarith [(a.angle hu).1]
  have ht : ContDiffAt ℝ 1 (arrival F ℓ) u :=
    ((contDiffAt_const.sub hp).inner ℝ contDiffAt_const).div (hv.inner ℝ contDiffAt_const) hn
  exact ⟨ht,F.E.toContinuousLinearMap.adjoint.contDiff.contDiffAt.comp u
    ((hp.add (ht.smul hv)).sub contDiffAt_const)⟩

end Centered

end Flows.Billiards3D.Front.Rotation
