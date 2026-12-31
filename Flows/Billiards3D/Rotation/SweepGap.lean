import Flows.Billiards3D.Rotation.SweepInverse
import Flows.Billiards3D.Rotation.RotationBound

/-! # Quantitative inverse bounds in the flight tube -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)



local notation "X" => E3 × E3
variable {x y : X} {A : ℝ}

/-- Projection to the normal line is nonexpanding. -/
theorem axial_gap (p v : E3) : |⟪p,F.N⟫-⟪v,F.N⟫| ≤ ‖p-v‖ := by
  rw [← inner_sub_left]
  simpa only [F.unit,mul_one] using abs_real_inner_le_norm (p-v) F.N

/-- Comparison of signed distances. -/
theorem signed_gap (ha : 1/2 ≤ ⟪x.2,F.N⟫) (hb : 1/4 ≤ ⟪y.2,F.N⟫)
    (hs : |signed F x.1 x.2| ≤ A) :
    |signed F x.1 x.2-signed F y.1 y.2| ≤ 4*(1+A)*dist x y := by
  have hx : 0 < ⟪x.2,F.N⟫ := by linarith
  have hy : 0 < ⟪y.2,F.N⟫ := by linarith
  have hq := axial_gap F (x.1-F.q) (y.1-F.q)
  rw [sub_sub_sub_cancel_right] at hq
  have hp := axial_gap F y.2 x.2
  have ht : (signed F x.1 x.2-signed F y.1 y.2)*⟪y.2,F.N⟫ =
      ⟪x.1-F.q,F.N⟫-⟪y.1-F.q,F.N⟫ + signed F x.1 x.2*(⟪y.2,F.N⟫-⟪x.2,F.N⟫) := by
    unfold signed
    field_simp
    ring
  have h := abs_add_le (⟪x.1-F.q,F.N⟫-⟪y.1-F.q,F.N⟫)
    (signed F x.1 x.2*(⟪y.2,F.N⟫-⟪x.2,F.N⟫))
  rw [← ht,abs_mul,abs_of_pos hy,abs_mul] at h
  have h₁ : ‖x.1-y.1‖ ≤ dist x y := by rw [← dist_eq_norm,Prod.dist_eq]; exact le_max_left _ _
  have h₂ : ‖y.2-x.2‖ ≤ dist x y := by
    rw [← dist_eq_norm,dist_comm,Prod.dist_eq]; exact le_max_right _ _
  nlinarith only [h.trans (add_le_add (hq.trans h₁)
    (mul_le_mul hs (hp.trans h₂) (abs_nonneg _) ((abs_nonneg _).trans hs))),
    mul_le_mul_of_nonneg_left hb (abs_nonneg (signed F x.1 x.2-signed F y.1 y.2))]

/-- Comparison of plane coordinates. -/
theorem foot_gap (ha : 1/2 ≤ ⟪x.2,F.N⟫) (hb : 1/4 ≤ ⟪y.2,F.N⟫)
    (hs : |signed F x.1 x.2| ≤ A) (hy : ‖y.2‖ = 1) :
    ‖foot F x.1 x.2-foot F y.1 y.2‖ ≤ 5*(1+A)*dist x y := by
  have hd := signed_gap F ha hb hs
  refine (project_le F _ _).trans ?_
  rw [show x.1-F.q-signed F x.1 x.2 • x.2-(y.1-F.q-signed F y.1 y.2 • y.2) =
    x.1-y.1-signed F x.1 x.2 • (x.2-y.2) -
      (signed F x.1 x.2-signed F y.1 y.2) • y.2 by module]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,hy,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₁ : ‖x.1-y.1‖ ≤ dist x y := by rw [← dist_eq_norm,Prod.dist_eq]; exact le_max_left _ _
  have h₂ : ‖x.2-y.2‖ ≤ dist x y := by rw [← dist_eq_norm,Prod.dist_eq]; exact le_max_right _ _
  linarith only [h₁,hd,mul_le_mul hs h₂ (norm_nonneg _) ((abs_nonneg _).trans hs)]

end Flows.Billiards3D.Front.Rotation
