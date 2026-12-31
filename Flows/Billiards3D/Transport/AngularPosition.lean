import Flows.Billiards3D.Transport.AngularSection
import Flows.Billiards3D.Fronts.FrontGeometry

/-! # Position estimates for the transverse derivative -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular


variable {P : Params} {o : E3} {x y : E3 × E3} {r : ℝ} {K J : End3}

/-- Projected transverse map on ambient vectors. -/
def projected (κ : ℝ) (a : Reflection.State) :=
  (Reflection.normal κ a).comp (Reflection.project a.1.2.1)

/-- Agreement at every transverse impact. -/
theorem projected_eq (j : Hit o r x) (hr : 0 < r) (hi : ⟪x.2,j.normal⟫ < 0)
    (h : ray P j K ∈ Reflection.domain P) :
    projected r⁻¹ (ray P j K) = normal r⁻¹ j.normal x.2 j.τ P.sf K := by
  have he := (Reflection.matrix_agreement (K := (K : Mat)) (inv_pos.mpr hr) hi h).1
  unfold projected
  rw [show Reflection.normal r⁻¹ (ray P j K) = _ from he]
  ext w
  simp only [ContinuousLinearMap.comp_apply,normal,perp_apply]
  rfl

/-- Global Lipschitz bound on the compact domain. -/
theorem projected_lip (P : Params) {κ : ℝ} (hk : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Reflection.domain P, ∀ b ∈ Reflection.domain P,
      ‖projected κ a - projected κ b‖ ≤ C * ‖a-b‖ := by
  apply Reflection.bounded_variation (Reflection.compact P)
  intro a ha
  exact ((Reflection.smooth_normal hk ha).clm_comp
    ((Reflection.proj_smooth _).comp a (f := fun y : Reflection.State => y.1.2.1)
      (by fun_prop))).of_le (by simp)

/-- State on the outgoing shifted section. -/
def exit (P : Params) (j : Hit o r x) := j.state (j.τ+P.sf)

/-- Distance flown up to the impact. -/
theorem length_eq (j : Hit o r x) (hp : ‖x.2‖ = 1) :
    j.τ = ‖j.point - x.1‖ := by
  rw [Hit.point,add_sub_cancel_left,norm_smul,hp,mul_one,Real.norm_eq_abs,abs_of_nonneg j.τ_nonneg]

/-- Variation of the data in position coordinates.
The two incoming rays meet the same lifted obstacle. The input
states and curvatures may be given on any incoming front. -/
theorem ray_bound (P : Params) (j : Hit o r x) (l : Hit o r y)
    (hr : 0 < r) (hp : ‖x.2‖ = 1) (hq : ‖y.2‖ = 1) (K J : End3) :
    ‖ray P j K - ray P l J‖ ≤
      (1+r⁻¹)*(1+P.sf)*‖exit P j - exit P l‖ + ‖x-y‖ + ‖K-J‖ := by
  have h := previous_lip P (exit P j) (exit P l)
  have hf : ‖j.point-l.point‖ ≤ (1+P.sf)*‖exit P j-exit P l‖ := by
    simpa only [previous,exit,Hit.state,add_sub_cancel_left,add_sub_cancel_right] using h
  have hn : ‖j.normal-l.normal‖ ≤ r⁻¹ * ‖j.point-l.point‖ := by
    rw [Hit.normal,Hit.normal,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have ht : |j.τ-l.τ| ≤ ‖j.point-l.point‖ + ‖x-y‖ := by
    rw [length_eq j hp,length_eq l hq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_fst_le (x-y)))
  have hd : ‖x.2-y.2‖ ≤ ‖x-y‖ := norm_snd_le (x-y)
  have ha := mul_le_mul_of_nonneg_left hf (inv_pos.mpr hr).le
  simp only [ray,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    sub_self,abs_zero,max_le_iff] at *
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;>
    linarith [norm_nonneg (K-J), norm_nonneg (j.point-l.point), norm_nonneg (x.2-y.2),
      norm_nonneg (j.normal-l.normal)]

end Flows.Billiards3D.Front.Angular
