import Flows.Billiards3D.Rotation.SweepReal
import Flows.Billiards3D.Rotation.RotationHeir

/-! # Uniform scale bounds for front regularization -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}


local notation "X" => E3 × E3
variable (F : Plane)


open Flows.Framework Motion
variable {T : Table}



/-- For Lemma 22.6. Product kernels at plane and time scale δ and tilt scale e. -/
structure Kernels (z : E2) (δ e C : ℝ) (m ψ : E2 → ℝ) (κ : ℝ → ℝ) : Prop where
  plane : UnitWeight m
  angle : UnitWeight ψ
  clock : UnitWeight κ
  plane_bound : HolderControl m 1 (C/δ^3)
  angle_bound : HolderControl ψ 1 (C/e^3)
  clock_bound : HolderControl κ 1 (C/δ^2)
  disk : ∀ u, m u ≠ 0 → u ∈ ball z δ
  cone : ∀ a, ψ a ≠ 0 → ‖a‖ ≤ e
  interval : ∀ s, κ s ≠ 0 → |s| ≤ δ

/-- Representation of the smoothed front measure. -/
def Smoothed (hT : T.FiniteHorizon) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z : E2) (m ψ : E2 → ℝ) (κ : ℝ → ℝ) (B : ℝ) :=
  ∃ ρ : Phase T → ℝ, HolderControl ρ 1 B ∧
    (∀ p, 0 ≤ ρ p) ∧ (∫ p, ρ p ∂vol hT) = 1 ∧ ∀ t : ℝ, ∀ G : Phase T → ℝ, Measurable G →
      ∀ D : ℝ, (∀ p, |G p| ≤ D) →
      (∫ p, ρ p * G ((flow hT).act t p) ∂vol hT) =
        ∫ a, ψ a * ∫ s, κ s * ∫ u, m u *
          G ((flow hT).act (t-s) (Motion.project hT (front F τ g z a u,velocity F g a u)))

/-- Comparison with the sixth power. -/
theorem sixth_power {C : ℝ} (hC : 0 < C) (hd : 0 < δ) (he : 0 < e)
    (hd' : δ ≤ 1/4) (he' : e ≤ 1/4) :
    C/δ^3*(C/e^3)*(C/δ^2) ≤ C^3/(δ*e)^6 := by
  have h : δ*e^3 ≤ 1 := (mul_le_of_le_one_right hd.le
    (pow_le_one₀ he.le (by linarith))).trans (by linarith)
  calc
    _ = C^3/(δ*e)^6 * (δ*e^3) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

/-- Uniform bound for a product kernel. -/
theorem smoothed (hT : T.FiniteHorizon) {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {C : ℝ} (hC : 0 < C) (hd : 0 < δ) (he : 0 < e) (hd' : δ ≤ 1/4) (he' : e ≤ 1/4)
    (hk : Kernels z δ e C m ψ κ) (hl : 0 ≤ L) (ha : 0 ≤ A)
    (hr : Regular (ball z δ) τ g L) (ht : ∀ u ∈ ball z δ, |τ u| ≤ A)
    (hs : 3*δ+e+(1+A)*(3*(L*δ+e)) < 1/2)
    (hc : ∀ u ∈ ball z δ, ∀ a, ‖a‖ ≤ e →
      ClearSegment T (front F τ g z a u) (velocity F g a u) δ) :
    Smoothed hT F τ g z m ψ κ ((mass T).toReal * (10*(1+(A+1))*(2*(1+L)*C^3))/(δ*e)^6) := by
  have hi := incoming_product hk.plane hk.angle hk.clock
    (show 0 < C/δ^3 by positivity) (show 0 < C/e^3 by positivity) (show 0 < C/δ^2 by positivity)
    hk.plane_bound hk.angle_bound hk.clock_bound hd' he' hk.disk hk.cone hk.interval
  obtain ⟨ρ,hρ,h⟩ := tilted_density F hT hk.plane hk.angle hk.clock hi hl ha hr ht hs hk.disk hc
  refine ⟨ρ,⟨by positivity,fun p => (hρ.bound p).trans ?_,fun p q => (hρ.variation p q).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩,h⟩
  all_goals
    rw [mul_div_assoc,mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sixth_power hC hd he hd' he') (by positivity))
      (by positivity)) (by positivity)

end Flows.Billiards3D.Front.Rotation
