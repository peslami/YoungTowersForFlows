import Flows.Billiards3D.Transport.PartsOblique

/-! # Intrinsic recovery of the plane parameter -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}

open ContinuousLinearMap
local notation "Frame" => E2 →L[ℝ] E3
variable {A : Frame}

/-- Gram operator of the spatial derivative. -/
def gram (A : Frame) := (adjoint A).comp A

/-- Recovery on the orthogonal complement of the velocity. -/
def recover (A : Frame) := (Ring.inverse (gram A)).comp (adjoint A)

/-- Invertibility of the Gram operator. -/
theorem gram_unit (ha : Function.Injective A) : IsUnit (gram A) := by
  have hi : Function.Injective (gram A) := (adjoint_comp_self_injective_iff A).mpr ha
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,
    (LinearMap.injective_iff_surjective (f := (gram A).toLinearMap)).mp hi⟩

/-- Left inverse. -/
theorem recover_apply (ha : Function.Injective A) (v : E2) : recover A (A v) = v :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ (gram_unit ha)) v

/-- Annihilation of the flight direction. -/
theorem recover_kill (h : ∀ v, ⟪A v,n⟫ = 0) : recover A n = 0 := by
  have he : adjoint A n = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [adjoint_inner_left,real_inner_comm,h,inner_zero_left]
  rw [recover,comp_apply,he,map_zero]

set_option synthInstance.maxHeartbeats 120000 in
/-- Local smoothness of recovery. -/
theorem recover_smooth (ha : Function.Injective A) : ContDiffAt ℝ 1 recover A := by
  have had : ContDiff ℝ 1 (fun B : Frame => adjoint B) :=
    (show (Frame) ≃ₗᵢ[ℝ] (E3 →L[ℝ] E2) from adjoint).contDiff
  have h : ContDiffAt ℝ 1 Ring.inverse (gram A) := by
    obtain ⟨u,hu⟩ := gram_unit ha
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact (h.comp A (had.clm_comp contDiff_id).contDiffAt).clm_comp had.contDiffAt

end Flows.Billiards3D.Front.Rotation.Transport
