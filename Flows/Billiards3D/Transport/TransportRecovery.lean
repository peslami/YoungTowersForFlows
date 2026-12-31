import Flows.Billiards3D.Transport.TransportSection

/-! # Recovery of tangent coordinates from a descendant -/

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
variable {f : E2 → J} {ψ : E2 → E2} {u : E2} {A : Frame}

open Angular
variable {m : StdPair}

/-- Reconstruction of transverse variations in a timed chart. -/
theorem timed_recovery (ha : T.Adm P) (hm : T.IsPair P m) (hu : u ∈ m.D)
    (hf : DifferentiableAt ℝ f (ψ u)) (hp : DifferentiableAt ℝ ψ u)
    (hi : Function.Surjective (fderiv ℝ ψ u))
    (he : ∀ᶠ v in 𝓝 u, f (ψ v) = (T.xf P.sf m.toStdGraph v,t-height T P m v)) :
    let K := sectionK T P m u
    let R := Chart.shift (Chart.readout m.toStdGraph,height T P m u,K)
    Function.Injective (spatial f (ψ u)) ∧
    (∀ v, ⟪spatial f (ψ u) v,m.vel u⟫ = 0) ∧
    (∀ v, K (spatial f (ψ u) v) = spin f (ψ u) v) ∧
    (∀ y : E3, ⟪y,m.vel u⟫ = 0 →
      spatial f (ψ u) (fderiv ℝ ψ u (R y)) = y ∧
      recover (spatial f (ψ u)) y = fderiv ℝ ψ u (R y)) ∧
    bend f (ψ u) = K := by
  intro K R
  have h := timed_frame hm hu hf hp he
  have hk (v) : K (spatial f (ψ u) v) = spin f (ψ u) v := by
    obtain ⟨w,rfl⟩ := hi v
    rw [(h w).1,(h w).2]
    exact section_action ha hm hu w
  have hj : Function.Injective (spatial f (ψ u)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v
    obtain ⟨w,rfl⟩ := hi v
    intro hv
    have hb := hk (fderiv ℝ ψ u w)
    rw [hv,map_zero,(h w).2] at hb
    rw [(h w).1,← hb,smul_zero,sub_zero] at hv
    have hw := m.toStdGraph.norm_le_norm_dpos u w
    rw [hv,norm_zero] at hw
    rw [norm_le_zero_iff.mp hw,map_zero]
  have ho (v) : ⟪spatial f (ψ u) v,m.vel u⟫ = 0 := by
    obtain ⟨w,rfl⟩ := hi v
    rw [(h w).1,inner_sub_left,real_inner_smul_left,StdGraph.inner_dpos_vel,
      StdGraph.inner_dvel_vel,mul_zero,sub_zero]
  obtain ⟨hs,hz,_,_,hB⟩ := hm.B_section ha hu
  have hr (y : E3) (hy : ⟪y,m.vel u⟫ = 0) :
      spatial f (ψ u) (fderiv ℝ ψ u (R y)) = y := by
    have hp' : ⟪K y,m.vel u⟫ = 0 := (hs _ _).trans (by rw [hz,inner_zero_right])
    have hv : m.dpos u (R y) = y + height T P m u • K y :=
      Chart.shifted_vector _ _ _ _ _ hy hp'
    have hw : m.dvel u (R y) = K y := by
      rw [← StdGraph.B_dpos,hv]
      obtain ⟨_,B,hp⟩ := (hm.hasPast ha).past u hu
      have hu' := (Uop_Uop_sub (hp.isUnit P.sf_pos.le) (hp.isUnit (P.sf_pos.le.trans hp.le))).1
      rw [← (hp.flat P.sf_pos).2] at hu'
      change (m.B u : Mat) _ = _
      rw [← hB]
      exact Uop_apply_add hu' _
    rw [(h _).1,hv,hw,add_sub_cancel_right]
  refine ⟨hj,ho,hk,fun y hy => ⟨hr y hy,?_⟩,?_⟩
  · exact (congrArg (recover (spatial f (ψ u))) (hr y hy)).symm.trans (recover_apply hj _)
  apply ContinuousLinearMap.ext
  intro y
  let v := y-⟪y,m.vel u⟫ • m.vel u
  have hv : ⟪v,m.vel u⟫ = 0 := by
    simp [v,inner_sub_left,real_inner_smul_left,m.norm_vel]
  have hb : bend f (ψ u) v = K v := by
    rw [bend,comp_apply,← hr v hv,recover_apply hj]
    exact (hk _).symm
  have hz' : K (m.vel u) = 0 := hz
  simpa [v,bend,recover_kill ho,hz'] using hb

end Flows.Billiards3D.Front.Rotation.Transport
