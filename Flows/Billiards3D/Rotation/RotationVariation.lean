import Flows.Billiards3D.Rotation.RotationTilt
import Flows.Billiards3D.Rotation.RotationStrip

/-! # Uniform size of the rotation and its first variations -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {F : Plane} {g : E2 → E2} {τ : E2 → ℝ} {u a z : E2} {l : ℝ}

/-- Position perturbation. -/
theorem front_gap (F : Plane) (hg : ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) (z : E2) (τ : E2 → ℝ) :
    ‖front F τ g z a u - front F τ g z 0 u‖ ≤ (3*|τ u|+‖u-z‖)*‖a‖ := by
  have he : front F τ g z a u - front F τ g z 0 u =
      τ u • (velocity F g 0 u-velocity F g a u) - ⟪a,u-z⟫ • velocity F g a u := by
    simp only [front,time,inner_zero_left,add_zero,smul_sub,add_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,show ‖velocity F g a u‖ = 1 from (unit F (inside hg ha)).1,
    mul_one,norm_sub_rev]
  exact (add_le_add (mul_le_mul_of_nonneg_left (velocity_gap F hg ha) (abs_nonneg _))
    (abs_real_inner_le_norm a (u-z))).trans (le_of_eq (by ring))

/-- One bound on both initial angular variations.
The constant depends only on the Hessian bound. -/
theorem variation (L : ℝ) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Plane) (g : E2 → E2) (a u : E2) (l : ℝ),
      DifferentiableAt ℝ g u → ‖fderiv ℝ g u‖ ≤ L → slope g (l • a) u ∈ region →
      let Z := vertical F g a l
      HasDerivAt (fun j : ℝ => velocity F g (j • a) u) (Z u) l ∧
      DifferentiableAt ℝ Z u ∧ ‖Z u‖ + ‖fderiv ℝ Z u‖ ≤ C*‖a‖ := by
  obtain ⟨M,hM,hb⟩ := uniform_altitude
  refine ⟨1+M+M*L,by positivity,?_⟩
  intro F g a u l hg hd hv Z
  let J := fderiv ℝ altitude
  let S := slope g (l • a)
  obtain ⟨h₁,h₂⟩ := hb _ hv
  have hj : DifferentiableAt ℝ J (S u) :=
    ((smooth_altitude hv).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hx := ((((hj.hasFDerivAt.comp u (same_hessian hg (l • a))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) a u)).smul_const F.N).const_add (F.E a))
  refine ⟨parameter_deriv F hv,hx.differentiableAt,?_⟩
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [F.E.norm_map,norm_smul,F.unit,mul_one,add_mul,one_mul]
    exact add_le_add le_rfl (((J (S u)).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
  · rw [show fderiv ℝ Z u = _ from hx.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(J (S u) 0 + fderiv ℝ J (S u) (fderiv ℝ g u w) a) • F.N‖ ≤ _
    rw [map_zero,zero_add,norm_smul,F.unit,mul_one]
    have h₃ := ((fderiv ℝ g u).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    have h₄ := ((fderiv ℝ J (S u)).le_opNorm _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) hM)
    exact ((fderiv ℝ J (S u) (fderiv ℝ g u w)).le_opNorm a).trans
      ((mul_le_mul_of_nonneg_right h₄ (norm_nonneg a)).trans (le_of_eq (by ring)))

end Flows.Billiards3D.Front.Rotation
