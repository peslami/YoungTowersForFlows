import Flows.Billiards3D.Rotation.SmoothPatch

/-! # Interpolation between local smooth tests -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

variable {b H G : J → ℝ} {x : J}

/-- Interpolation using a cutoff. -/
def blend (b H G : J → ℝ) (x : J) := b x * H x + (1-b x) * G x

/-- Differential of the interpolated test. -/
theorem blend_deriv (hb : ContDiff ℝ 1 b) (hh : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 G)
    (x v : J) :
    fderiv ℝ (blend b H G) x v =
      b x * fderiv ℝ H x v + (1-b x) * fderiv ℝ G x v +
      fderiv ℝ b x v * (H x-G x) := by
  have hd := hb.differentiable one_ne_zero x
  have he := hh.differentiable one_ne_zero x
  have hf := hg.differentiable one_ne_zero x
  have hu := (differentiableAt_const (1:ℝ)).sub hd
  change fderiv ℝ (b*H + ((fun _ => (1:ℝ))-b)*G) x v = _
  rw [fderiv_add (hd.mul he) (hu.mul hf),fderiv_mul hd he,
    fderiv_mul hu hf,fderiv_sub (differentiableAt_const _) hd]
  simp
  ring

/-- Endpoint derivatives. -/
theorem endpoint {b : J → ℝ} (hb : ∀ y, b y ∈ Icc (0:ℝ) 1)
    (h : b x = 0 ∨ b x = 1) : fderiv ℝ b x = 0 := by
  rcases h with h|h
  · exact IsLocalMin.fderiv_eq_zero (.of_forall fun y => h.trans_le (hb y).1)
  exact IsLocalMax.fderiv_eq_zero (.of_forall fun y => (hb y).2.trans_eq h.symm)

/-- Convex error bound. -/
theorem weighted {u v t ε : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : t ≠ 0 → |u| ≤ ε) (hv : t ≠ 1 → |v| ≤ ε) :
    |t*u+(1-t)*v| ≤ ε := by
  by_cases h : t = 0
  · subst t; simpa using hv zero_ne_one
  by_cases h' : t = 1
  · subst t; simpa using hu one_ne_zero
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hu h) ht.1)
    (mul_le_mul_of_nonneg_left (hv h') (sub_nonneg.mpr ht.2))).trans_eq (by ring)

end Flows.Billiards3D.Front.Smoothing
