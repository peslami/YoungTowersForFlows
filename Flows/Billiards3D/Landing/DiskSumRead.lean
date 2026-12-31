import Flows.Billiards3D.Rotation.SweepHeir

/-! # Observations of one disk at a fixed tilt -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
  {z : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {G : Phase T → ℝ} {δ e C L B t : ℝ}

/-- Observation of the rotated disk.
Integrate in the plane at fixed tilt and time, then in the time shift. -/
def diskRead (hT : T.FiniteHorizon) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z : E2) (m : E2 → ℝ) (κ : ℝ → ℝ) (G : Phase T → ℝ) (t : ℝ) (a : E2) :=
  ∫ s, κ s * ∫ u, m u * G ((flow hT).act (t-s)
    (Motion.project hT (front F τ g z a u,velocity F g a u)))

/-- Error after integration against a normalized weight.
The comparison is needed only where the weight is nonzero. -/
theorem UnitWeight.error {U : Type} [MeasureSpace U] {w f : U → ℝ} {b D : ℝ}
    (hw : UnitWeight w) (hm : Measurable f)
    (hf : ∀ x, w x ≠ 0 → |f x - b| ≤ D) :
    |(∫ x, w x * f x) - b| ≤ D := by
  have hi : Integrable w := Integrable.of_integral_ne_zero (by rw [hw.total]; norm_num)
  have h (x : U) : ‖w x * (f x - b)‖ ≤ w x * D := by
    by_cases hx : w x = 0
    · simp [hx]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.nonneg x)]
    exact mul_le_mul_of_nonneg_left (hf x hx) (hw.nonneg x)
  have hd : Integrable (fun x => w x * (f x - b)) :=
    (hi.mul_const D).mono' (hw.meas.mul (hm.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ h)
  have he : (∫ x, w x * f x) - b = ∫ x, w x * (f x - b) := by
    have he : (fun x => w x * f x) = fun x => w x * (f x - b) + w x * b := by
      funext x
      ring
    rw [he,integral_add hd (hi.mul_const b),integral_mul_const,hw.total,one_mul,add_sub_cancel_right]
  rw [he,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hd.norm (hi.mul_const D) h).trans_eq
    (by rw [integral_mul_const,hw.total,one_mul]))

end Flows.Billiards3D.Front.Rotation
