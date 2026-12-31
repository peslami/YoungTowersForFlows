import Flows.Billiards3D.Rotation.RotationDensity

/-! # Perimeter of the exact image of a disk -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Surface

variable {P : Params} {q p : E2 → E3} {z u v y : E2} {d L r : ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

variable {C : ℝ}

omit ho in
/-- Upper coordinate Lipschitz constant. -/
theorem coord_bound (hb : ∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ C)
    (hu : u ∈ ball z d) (hv : v ∈ ball z d) :
    ‖coord O q z u-coord O q z v‖ ≤ C*‖u-v‖ := by
  rw [coord,coord,← map_sub,← map_sub,sub_sub_sub_cancel_right]
  refine (norm_projE_le _).trans ((O.symm.norm_map _).le.trans ?_)
  exact (convex_ball z d).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (a.smooth x hx).1.differentiableAt one_ne_zero) hb hv hu

omit ho in
/-- Image lies in a comparable round disk. -/
theorem image_bound (hc : 0 < C) (hb : ∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ C)
    (hd : r < d) : coord O q z '' ball z r ⊆ ball 0 (C*r) := by
  rintro _ ⟨x,hx,rfl⟩
  have hh := a.coord_bound (O:=O) hb (ball_subset_ball hd.le hx) (mem_ball_self a.radius)
  rw [show coord O q z z = 0 by simp [coord],sub_zero,← dist_eq_norm] at hh
  exact mem_ball_zero_iff.mpr (hh.trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hx) hc))

/-- Length of the recentered boundary. -/
theorem perimeter (hc : 0 < C) (hb : ∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ C)
    (hr : 0 < r) (hd : r < d) :
    (Measure.hausdorffMeasure 1).real (frontier (coord O q z '' ball z r)) ≤
      C*r*(Measure.hausdorffMeasure 1).real (sphere (0:E2) 1) := by
  let c := coord O q z
  let f := fun x => c (z+r • x)
  have hg := (a.good_disk ho hr hd).2.1
  have hs : closure (ball z r) ⊆ ball z d :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hd)
  have he : frontier (c '' ball z r) = c '' sphere z r := by
    rw [frontier_image (F := c) isBounded_ball isOpen_ball
      ((a.chartHomeo ho).continuousOn.mono hs) ((a.inverse ho).1.mono hs) hg.isOpen,
      frontier_ball _ hr.ne']
  have h₁ (x : E2) (hx : x ∈ sphere 0 1) : z+r • x ∈ ball z d := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,mem_sphere_zero_iff_norm.mp hx,mul_one]
    exact hd
  have hl : LipschitzOnWith ⟨C*r,mul_nonneg hc.le hr.le⟩ f (sphere 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    refine (a.coord_bound (O:=O) hb (h₁ x hx) (h₁ y hy)).trans ?_
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_assoc C r _).symm.le
  have h₂ : c '' sphere z r ⊆ f '' sphere 0 1 := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨r⁻¹ • (x-z),?_,?_⟩
    · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
        ← dist_eq_norm,mem_sphere.mp hx,inv_mul_cancel₀ hr.ne']
    · unfold f
      rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  have hh := (measure_mono h₂).trans (hl.hausdorffMeasure_image_le zero_le_one)
  rw [ENNReal.rpow_one] at hh
  have ht := (admissible_ball (r:=1) zero_lt_one).length_lt_top
  rw [frontier_ball _ one_ne_zero] at ht
  rw [Measure.real,Measure.real,he]
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ht.ne) hh
  rw [ENNReal.toReal_mul] at H
  exact H

end Surface

end Flows.Billiards3D.Front.Rotation
