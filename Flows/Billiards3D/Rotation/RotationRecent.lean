import Flows.Billiards3D.Rotation.RotationRegular

/-! # Arrival patches of recently reflected leaves -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K L : ℝ}

/-- A single lifted obstacle for the entire leaf. -/
theorem same_ball (hT : T.Adm P) (hp : T.IsPair P ℓ) (hd : P.δ ≤ P.sf/8)
    (ht : ∀ u ∈ ℓ.D, T.back (ℓ.phase u) ≤ 9*P.sf/8) :
    ∃ i z, ∀ u ∈ ℓ.D, ∃ x : E3 × E3, ‖x.1-T.ctr i z‖ = T.radius i ∧
      0 < ⟪x.2,x.1-T.ctr i z⟫ ∧ ℓ.phase u = flow0 (T.back (ℓ.phase u)) x ∧
      P.sf ≤ T.back (ℓ.phase u) := by
  have hg := hp.std.isGen.graph
  have h₀ := hg.zero_mem
  have h (u) (hu : u ∈ ℓ.D) (x : E3 × E3) (hx : x ∈ T.MPos)
      (he : ℓ.phase u = flow0 (T.back (ℓ.phase u)) x) (hs : P.sf ≤ T.back (ℓ.phase u)) :
      ‖ℓ.pos u-x.1‖ ≤ 9*P.sf/8 := by
    have hh : ℓ.pos u = x.1 + T.back (ℓ.phase u) • x.2 := congrArg Prod.fst he
    rw [hh,add_sub_cancel_left,norm_smul,hx.1,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (P.sf_pos.le.trans hs)]
    exact ht u hu
  obtain ⟨x,hx,_,he,_,hs⟩ := (hp.hasPast hT).base h₀
  have hx₁ := h _ h₀ _ hx he hs
  obtain ⟨_,i,z,hx₂,_⟩ := hx
  refine ⟨i,z,?_⟩
  intro u hu
  obtain ⟨y,hy,_,hf,_,hr⟩ := (hp.hasPast hT).base hu
  have hy₁ := h _ hu _ hy hf hr
  obtain ⟨_,j,w,hy₂,hy₃⟩ := hy
  suffices (i,z) = (j,w) by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨y,hy₂,hy₃,hf,hr⟩
  by_contra hn
  have hg' := hg.norm_pos_sub_lt h₀ hu
  rw [norm_sub_rev] at hx₁
  linarith only [hg',hx₁,hy₁,hT.const.sep.far hx₂ hn,hy₂,hd,P.sf_pos,
    show P.τmin = 4*P.sf by unfold TableConst.sf; ring,
    norm_sub_le_norm_sub_add_norm_sub x.1 (ℓ.pos 0) (ℓ.pos u),
    norm_sub_le_norm_sub_add_norm_sub x.1 (ℓ.pos u) y.1,
    norm_sub_le_norm_sub_add_norm_sub x.1 y.1 (T.ctr j w)]

namespace Centered
variable (a : Centered P ℓ F h)
include a

/-- Identification of the unadvanced leaf. -/
theorem original (hu : u ∈ domain F ℓ) :
    velocity F (grad F ℓ) 0 u = ℓ.vel (inv F ℓ u) ∧
    source F (delay F ℓ h) (grad F ℓ) h u = ℓ.pos (inv F ℓ u) := by
  obtain ⟨hx,he⟩ := inv_mem hu
  have ht : velocity F (grad F ℓ) 0 u = ℓ.vel (inv F ℓ u) := by
    rw [velocity,slope,add_zero,grad,ray,lift_project F (ℓ.norm_vel _)
      (by linarith [(a.angle hx).1])]
  have hf := a.point_eq hx
  rw [he] at hf
  exact ⟨ht,by rw [source,ht,delay,sub_add_cancel,hf,point,add_sub_cancel_right]⟩

/-- Zero tilt recovers the advanced front. -/
theorem advanced (hu : u ∈ domain F ℓ) (z : E2) :
    (front F (delay F ℓ h) (grad F ℓ) z 0 u,velocity F (grad F ℓ) 0 u) =
      flow0 h (ℓ.phase (inv F ℓ u)) := by
  obtain ⟨hx,he⟩ := inv_mem hu
  have hf := a.point_eq hx
  rw [he] at hf
  refine Prod.ext ?_ (a.original hu).1
  change front _ _ _ _ _ _ = ℓ.pos _ + h • ℓ.vel _
  rw [front,time,inner_zero_left,add_zero,delay,(a.original hu).1,hf,point]
  module

end Centered

end Flows.Billiards3D.Front.Rotation
