import Flows.Billiards3D.Rotation.RotationProjection

/-! # Secants in the plane of arrival -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {F : Plane} {P : Params} {g : E2 → E2} {τ : E2 → ℝ}
  {D : Set E2} {a u v z : E2} {U h ε : ℝ}

/-- Velocity secants under rotation.
Integrate the vertical derivative in the slope plane, with no
restriction on the size of its derivative in the position chart. -/
theorem velocity_secants :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Plane) (g : E2 → E2) (a u v : E2),
      ‖g u‖ ≤ 1/2 → ‖g v‖ ≤ 1/2 → ‖a‖ ≤ 1/4 →
      let p := velocity F g 0
      let V := velocity F g a
      ‖(V v - V u) - (p v - p u)‖ ≤ C*‖a‖*‖p v - p u‖ := by
  obtain ⟨C,hC,hv⟩ := variation 1 zero_le_one
  refine ⟨C,hC,?_⟩
  intro F g a u v hu hw ha p V
  let f := fun j : ℝ => velocity F id (j • a)
  let Z := fun j => vertical F id a j
  let S := closedBall (0:E2) (1/2)
  have h (j) (hj : j ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ S) :=
    hv F id a x j (differentiableAt_id) (by simp) (inside
      (by simpa [S] using hx : ‖id x‖ ≤ 1/2) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hj.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hj.2).trans ha))
  have hu' : g u ∈ S := by simpa [S] using hu
  have hv' : g v ∈ S := by simpa [S] using hw
  have hd (j) (hj : j ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun k => f k (g v)-f k (g u)) (Z j (g v)-Z j (g u)) j :=
    (h j hj _ hv').1.sub (h j hj _ hu').1
  have hb (j) (hj : j ∈ Icc (0:ℝ) 1) :
      ‖deriv (fun k => f k (g v)-f k (g u)) j‖ ≤ C*‖a‖*‖g v-g u‖ := by
    rw [(hd j hj).deriv]
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (h j hj x hx).2.1)
      (fun x hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (h j hj x hx).2.2) hu' hv'
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun j hj => (hd j hj).differentiableAt) hb (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simp only [f,one_smul,zero_smul,sub_zero,norm_one,mul_one] at hh
  have hg : ‖g v-g u‖ ≤ ‖p v-p u‖ := by
    simpa only [p,velocity,project_lift,slope,add_zero] using project_le F (p v) (p u)
  exact hh.trans (mul_le_mul_of_nonneg_left hg (by positivity))

/-- Front before the fixed advance. -/
def source (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (h : ℝ) (u : E2) :=
  F.Q u - (τ u+h) • velocity F g 0 u

/-- Plane coordinates in terms of velocity. -/
theorem plane_gap (hu : u ∈ D) (hv : v ∈ D) (hg : ‖g u‖ ≤ 1/2)
    (hc : LocalCone P.aplus (3/4*P.sf)
      ((fun i => (source F τ g h i,velocity F g 0 i)) '' D))
    (ht : |τ v - τ u| ≤ 1/2*‖v-u‖) (hb : |τ v+h| ≤ U) :
    ‖v-u‖ ≤ 2*(P.aplus⁻¹+U)*‖velocity F g 0 v-velocity F g 0 u‖ := by
  let p := velocity F g 0
  let q := source F τ g h
  have ha := P.aplus_pos
  have h₁ : P.aplus*‖q v-q u‖^2+3/4*P.sf*‖p v-p u‖^2 ≤ ⟪q v-q u,p v-p u⟫ :=
    hc.2 (q u,p u) ⟨u,hu,rfl⟩ (q v,p v) ⟨v,hv,rfl⟩
  have h₂ : ‖q v-q u‖ ≤ P.aplus⁻¹ * ‖p v-p u‖ := by
    rw [← div_eq_inv_mul,le_div_iff₀ ha]
    rcases (norm_nonneg (q v-q u)).eq_or_lt with he|he
    · rw [← he,zero_mul]; exact norm_nonneg _
    apply le_of_mul_le_mul_left _ he
    nlinarith [real_inner_le_norm (q v-q u) (p v-p u),
      mul_nonneg P.sf_pos.le (sq_nonneg ‖p v-p u‖)]
  have h₃ : F.E (v-u) = (q v-q u) + ((τ v+h) • (p v-p u)+(τ v-τ u) • p u) := by
    simp only [q,source,Plane.Q,p,map_sub]
    module
  have h₄ := norm_add_le (q v-q u) ((τ v+h) • (p v-p u)+(τ v-τ u) • p u)
  rw [← h₃,F.E.norm_map] at h₄
  have h₅ := norm_add_le ((τ v+h) • (p v-p u)) ((τ v-τ u) • p u)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    show ‖p u‖ = 1 from (unit F (inside hg (a:=0) (by norm_num))).1] at h₅
  change ‖v-u‖ ≤ 2*(P.aplus⁻¹+U)*‖p v-p u‖
  linarith only [h₂,h₄,h₅,ht,mul_le_mul_of_nonneg_right hb (norm_nonneg (p v-p u))]

end Flows.Billiards3D.Front.Rotation
