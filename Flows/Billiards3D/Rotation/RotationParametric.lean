import Flows.Billiards3D.Rotation.RotationUniform

/-! # The tilted front as a parametrized surface -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {F : Plane} {P : Params} {g : E2 → E2} {τ : E2 → ℝ}
  {a u v z : E2} {U d : ℝ}

/-- Lower expansion in position. -/
def expansion (P : Params) (U : ℝ) := (1/4:ℝ)/(1+U*P.b⁻¹)

/-- Position controls the original plane coordinates. -/
theorem surface_lower {T : E2 → ℝ} {p q : E2 → E3}
    (he : ∀ w ∈ ball z d, F.Q w = q w+T w • p w)
    (hp : ‖p u‖ = 1) (ht : |T v| ≤ U)
    (hs : |T v-T u| ≤ 3/4*‖v-u‖) (hu : u ∈ ball z d) (hv : v ∈ ball z d)
    (hc : LocalCone P.aplus P.b ((fun x => (q x,p x)) '' ball z d)) :
    expansion P U*‖v-u‖ ≤ ‖q v-q u‖ := by
  have h1 : P.aplus*‖q v-q u‖^2+P.b*‖p v-p u‖^2 ≤ ⟪q v-q u,p v-p u⟫ :=
    hc.2 (q u,p u) ⟨u,hu,rfl⟩ (q v,p v) ⟨v,hv,rfl⟩
  have h2 : ‖p v-p u‖ ≤ P.b⁻¹*‖q v-q u‖ := by
    rw [← div_eq_inv_mul,le_div_iff₀ P.b_pos]
    rcases (norm_nonneg (p v-p u)).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; exact norm_nonneg _
    apply le_of_mul_le_mul_right _ hz
    nlinarith [real_inner_le_norm (q v-q u) (p v-p u),mul_nonneg P.aplus_pos.le
      (sq_nonneg ‖q v-q u‖)]
  have h3 : ‖v-u‖ ≤ ‖q v-q u‖+((U)*(P.b⁻¹*‖q v-q u‖)+3/4*‖v-u‖) := by
    have h4 : F.E (v-u) = q v-q u + (T v • (p v-p u)+(T v-T u) • p u) := by
      rw [show F.E (v-u) = F.Q v-F.Q u by simp [Plane.Q],he v hv,he u hu]
      module
    conv_lhs => rw [← F.E.norm_map (v-u),h4]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hp,mul_one]
    exact add_le_add (mul_le_mul ht h2 (norm_nonneg _) ((abs_nonneg _).trans ht)) hs
  have := P.b_pos
  have := P.sf_pos
  have := (abs_nonneg _).trans ht
  rw [expansion,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- Surface over a disk. -/
theorem rotated_surface (hd : 0 < d) (hU : 0 ≤ U) (ha : ‖a‖ ≤ 1/4)
    (hg : ∀ u ∈ ball z d, ‖g u‖ ≤ 1/2)
    (hclose : ∀ u ∈ ball z d, ‖g u-g z‖ ≤ 1/12)
    (ht : ∀ u ∈ ball z d, HasFDerivAt τ (innerSL ℝ (g u)) u)
    (hs : ∀ u ∈ ball z d, ContDiffAt ℝ 1 g u ∧ ContDiffAt ℝ 1 τ u)
    (hb : ∀ u ∈ ball z d, |time τ z a u| ≤ U)
    (hc : LocalCone P.aplus P.b
      ((fun u => (front F τ g z a u,velocity F g a u)) '' ball z d)) :
    Surface P (front F τ g z a) (velocity F g a) z d (expansion P U) := by
  have h (u) (hu : u ∈ ball z d) := unit F (inside (hg u hu) ha)
  have hf (u) (hu : u ∈ ball z d) : slope g a u ∈ region := inside (hg u hu) ha
  refine ⟨hd,by have := P.b_pos; unfold expansion; positivity,?_,fun u hu => (h u hu).1,
    ?_,?_,?_,hc⟩
  · intro u hu
    have hp : ContDiffAt ℝ 1 (velocity F g a) u :=
      (F.E.contDiff.contDiffAt.add (((smooth_altitude (hf u hu)).of_le (by simp)).smul
        contDiffAt_const)).comp u ((hs u hu).1.add contDiffAt_const)
    have hq : ContDiffAt ℝ 1 F.Q u := contDiffAt_const.add F.E.contDiff.contDiffAt
    have ht' : ContDiffAt ℝ 1 (time τ z a) u :=
      (hs u hu).2.add (contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const))
    exact ⟨hq.sub (ht'.smul hp),hp⟩
  · intro u hu w
    exact (front_deriv (F := F) (ht u hu) ((hs u hu).1.differentiableAt one_ne_zero)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) hf) z w).2
  · intro u hu
    obtain ⟨hu₁,hu₂⟩ := h u hu
    obtain ⟨hz₁,hz₂⟩ := h z (mem_ball_self hd)
    have he := direction_inverse F hu₁ hz₁ hu₂ hz₂
    rw [project_lift,project_lift,slope,slope,add_sub_add_right_eq_sub] at he
    exact he.trans (by linarith [hclose u hu])
  · intro u hu v hv
    apply surface_lower (F := F) (T := time τ z a) (p := velocity F g a)
      (fun w _ => (sub_add_cancel _ _).symm) (h u hu).1 (hb v hv) _ hu hv hc
    rw [← Real.norm_eq_abs]
    apply (convex_ball z d).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (time_deriv (ht w hw) z a).differentiableAt) _ hu hv
    intro w hw
    rw [(time_deriv (ht w hw) z a).fderiv]
    simpa [region] using hf w hw

end Flows.Billiards3D.Front.Rotation
