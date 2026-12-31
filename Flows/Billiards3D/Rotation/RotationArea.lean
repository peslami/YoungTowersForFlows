import Flows.Billiards3D.Rotation.RotationDomain

/-! # Densities for the image of plane area -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {u : E2} {L D : ℝ}

/-- Weight. -/
structure Weight (S : Set E2) (f : E2 → ℝ) (a b L : ℝ) : Prop where
  lower : ∀ x ∈ S, a ≤ f x
  upper : ∀ x ∈ S, f x ≤ b
  lip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L*‖x-y‖

/-- Jac. -/
def jac (f : E2 → E2) (u : E2) := |(fderiv ℝ f u).det|

/-- Det lower. -/
theorem det_lower {f : E2 → E2} (hf : DifferentiableAt ℝ f u)
    (hl : 0 < L) (h : ∀ᶠ x in 𝓝 u, ‖x-u‖ ≤ L*‖f x-f u‖) :
    L⁻¹^2 ≤ jac f u := by
  have hb := le_norm_fderiv hf.hasFDerivAt (K := L⁻¹)
    (h.mono fun _ hx => (inv_mul_le_iff₀ hl).mpr hx)
  let t : E2 := EuclideanSpace.single 0 1
  have ht : ‖t‖ = 1 := by simp [t]
  have h1 := norm_le_mul_abs_det (fderiv ℝ f u) ht (a := L) fun v => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_rot90,ht,one_mul]
    exact (inv_mul_le_iff₀ hl).mp (hb v)
  have h2 := (hb t).trans h1
  rw [ht,mul_one] at h2
  rw [sq,inv_mul_le_iff₀ hl]
  exact h2

/-- Det bounds. -/
theorem det_bounds {A B : E2 →L[ℝ] E2} (ha : ∀ w, ‖w‖ = 1 → ‖A w‖ ≤ L)
    (hb : ∀ w, ‖w‖ = 1 → ‖B w‖ ≤ L)
    (h : ∀ w, ‖w‖ = 1 → ‖A w-B w‖ ≤ D) :
    |A.det| ≤ 2*L^2 ∧ abs (|A.det| - |B.det|) ≤ 4*L*D := by
  let e (i : Fin 2) : E2 := EuclideanSpace.single i 1
  have he (i) : ‖e i‖ = 1 := by simp [e]
  have aux (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have a1 (i j) := (aux _ j).trans (ha (e i) (he i))
  have b1 (i j) := (aux _ j).trans (hb (e i) (he i))
  have c1 (i j) : |A (e i) j-B (e i) j| ≤ D := (aux _ j).trans (h (e i) (he i))
  have hl := (abs_nonneg _).trans (a1 0 0)
  have hd := (abs_nonneg _).trans (c1 0 0)
  have big (i j k l) : |A (e i) j*A (e k) l| ≤ L^2 := by
    rw [abs_mul,sq]; exact mul_le_mul (a1 _ _) (a1 _ _) (abs_nonneg _) hl
  have small (i j k l) : |A (e i) j*A (e k) l-B (e i) j*B (e k) l| ≤ 2*L*D := by
    rw [show ∀ x y z w : ℝ, x*y-z*w = x*(y-w)+(x-z)*w by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul (a1 i j) (c1 k l) (abs_nonneg _) hl,
      mul_le_mul (c1 i j) (b1 k l) (abs_nonneg _) hd]
  rw [det_E2,det_E2]
  constructor
  · exact (abs_sub _ _).trans ((add_le_add (big 0 0 1 1) (big 1 0 0 1)).trans (by linarith))
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (small 0 0 1 1) (small 1 0 0 1)).trans (by linarith))

/-- Inverse lip. -/
theorem inverse_lip {A B : E2 →L[ℝ] E2} {a b : E2 →L[ℝ] E2}
    (ha : A*a = 1) (hb : B*b = 1) (hL : 0 < L)
    (h₁ : ∀ w, L*‖w‖ ≤ ‖A w‖) (h₂ : ∀ w, L*‖w‖ ≤ ‖B w‖)
    (hd : ∀ w, ‖(B-A) w‖ ≤ D*‖w‖) (w : E2) :
    ‖a w-b w‖ ≤ L⁻¹*(D*(L⁻¹*‖w‖)) := by
  have h₃ : A (a w) = w := DFunLike.congr_fun ha w
  have h₄ : B (b w) = w := DFunLike.congr_fun hb w
  have he : ‖b w‖ ≤ L⁻¹*‖w‖ := (le_inv_mul_iff₀ hL).mpr ((h₂ _).trans_eq (congrArg norm h₄))
  rw [le_inv_mul_iff₀ hL]
  refine (h₁ _).trans ?_
  rw [map_sub,h₃,show w - A (b w) = (B-A) (b w) by rw [sub_apply,h₄]]
  exact (hd _).trans (mul_le_mul_of_nonneg_left he (by
    have := hd (EuclideanSpace.single 0 1)
    simpa using (norm_nonneg _).trans this))

end Flows.Billiards3D.Front.Rotation
