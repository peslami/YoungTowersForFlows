import Flows.Billiards3D.Rotation.RotationSecants

/-! # The cone inequalities for all sufficiently small linear tilts -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {F : Plane} {P : Params} {g : E2 → E2} {τ : E2 → ℝ}
  {D : Set E2} {a u v z : E2} {U h ε : ℝ}

/-- Comparison of secants.
The linear change in the arrival time cancels the slope increment
exactly in the signed projection. -/
theorem compare (hU : 0 ≤ U) (hs : small U h ε)
    (hu : ‖g u‖ ≤ 1/2) (hv : ‖g v‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4)
    (hz : ‖v-z‖ ≤ 1) (he : ‖a‖ ≤ ε) (ht : |τ v-τ u| ≤ 1/2*‖v-u‖)
    (hb : |τ v+h| ≤ U) (h₁ : 3*‖a‖*‖v-u‖ ≤ ε*‖velocity F g 0 v-velocity F g 0 u‖)
    (h₂ : ‖(velocity F g a v-velocity F g a u)-(velocity F g 0 v-velocity F g 0 u)‖ ≤
      ε*‖velocity F g 0 v-velocity F g 0 u‖) :
    let p := velocity F g 0
    let q := source F τ g h
    let V := velocity F g a
    let Q := front F τ g z a
    ⟪Q v-Q u,V u⟫ ≤ ⟪q v-q u,p u⟫ ∧ ‖V v-V u‖ ≤ 5/4*‖p v-p u‖ ∧
      ‖Q v-Q u‖ ≤ ‖q v-q u‖+3/2*h*‖p v-p u‖ := by
  intro p q V Q
  have H (w) (hw : ‖g w‖ ≤ 1/2) : ‖V w‖ = 1 := (unit F (inside hw ha)).1
  have H' (w) (hw : ‖g w‖ ≤ 1/2) : ‖p w‖ = 1 :=
    (unit F (inside hw (a:=0) (by norm_num))).1
  have h₃ : |⟪a,v-z⟫| ≤ ε := (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hz).trans he)
  have h₄ : |(0:ℝ)| ≤ ε*‖p v-p u‖^2 := by
    rw [abs_zero]
    exact mul_nonneg hs.1 (sq_nonneg _)
  obtain ⟨h₅,h₆⟩ := projection_gain hs hU hb h₃ h₄ (norm_nonneg _)
    (norm_nonneg (V v-V u)) ((abs_norm_sub_norm_le _ _).trans h₂)
  refine ⟨?_,h₆,?_⟩
  · change ⟪(F.Q v-time τ z a v • V v)-(F.Q u-time τ z a u • V u),V u⟫ ≤
      ⟪(F.Q v-(τ v+h) • p v)-(F.Q u-(τ u+h) • p u),p u⟫
    rw [projection_identity F (H u hu) (H v hv),projection_identity F (H' u hu) (H' v hv),
      show dir F (V u) = g u+a from project_lift F _,show dir F (p u) = g u+0 from project_lift F _,
      add_zero,inner_add_left,time,time]
    rw [show ⟪a,v-u⟫ = ⟪a,v-z⟫ - ⟪a,u-z⟫ by rw [← inner_sub_right,sub_sub_sub_cancel_right]]
    linarith only [h₅]
  · have h₇ : |⟪a,v-z⟫-⟪a,u-z⟫|+|τ v+h-(τ u+h)| * ‖V u-p u‖ ≤ ε*‖p v-p u‖ := by
      rw [← inner_sub_right,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
      refine le_trans (add_le_add (abs_real_inner_le_norm _ _)
        (mul_le_mul ht (velocity_gap F hu ha) (norm_nonneg _) (by positivity))) ?_
      exact le_trans (by nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (v-u))]) h₁
    have h₈ := displacement_error hU hs hb h₃ h₇ h₂ (H u hu) h₆
    have eq (w) : Q w = q w+((τ w+h) • p w-(τ w+h-h+⟪a,w-z⟫) • V w) := by
      simp only [Q,q,p,V,front,source,time,add_sub_cancel_right]
      abel
    rw [eq v,eq u,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add le_rfl h₈)

end Flows.Billiards3D.Front.Rotation
