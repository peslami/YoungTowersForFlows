module

public import Flows.Anosov.RelativeMotion.RelativeLength

/-! # Removing the relative length component -/

@[expose] public section
open Set Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
variable {a b y z v t D E η : ℝ} {w : ℝ → ℝ} {U : ℝ → ℝ → ℝ}

/-- Projection.
Subtract the multiple of the total value determined by relative length. -/
def project (w : ℝ → ℝ) (a b : ℝ) (U : ℝ → ℝ → ℝ) (y z : ℝ) :=
  U y z - ell w y z / ell w a b * U a b

/-- Subtraction invariance.
Remove a multiple of relative length before applying the projection. -/
theorem project_sub (h : ell w a b ≠ 0) (c : ℝ) (U : ℝ → ℝ → ℝ) (y z : ℝ) :
    project w a b (fun u v => U u v - ell w u v * c) y z = project w a b U y z := by
  unfold project
  field_simp
  ring

/-- Vanishing projection.
Apply the projection to a multiple of the relative length. -/
theorem project_zero (h : ell w a b ≠ 0) (c : ℝ) (y z : ℝ) :
    project w a b (fun u v => ell w u v * c) y z = 0 := by
  unfold project
  field_simp
  ring

/-- Cancellation in tests.
Compare normalized values on two intervals with nonzero relative lengths. -/
theorem test_cancel (hy : ell w y z ≠ 0) (hv : ell w v t ≠ 0) (a b : ℝ)
    (U : ℝ → ℝ → ℝ) :
    project w a b U y z / ell w y z - project w a b U v t / ell w v t =
      U y z / ell w y z - U v t / ell w v t := by
  simp only [project,div_eq_mul_inv]
  have he (d u : ℝ) (hd : d ≠ 0) :
      (u - d * (ell w a b)⁻¹ * U a b) * d⁻¹ = u * d⁻¹ - (ell w a b)⁻¹ * U a b := by
    field_simp
  rw [he _ _ hy,he _ _ hv]
  ring

/-- Rescaling the power bound.
Compare the local and full interval lengths. -/
theorem length_power {d L : ℝ} (hd : 0 ≤ d) (hl : 0 < L) (he : d ≤ L)
    (hη : 0 < η) (hη' : η ≤ 1) :
    d * L^η ≤ d^η * L := by
  rcases hd.eq_or_lt with h|h
  · rw [← h,zero_mul,Real.zero_rpow hη.ne',zero_mul]
  have hd' : d^η * d^(1-η) = d := by rw [← rpow_add h,show η+(1-η) = 1 by ring, rpow_one]
  have hl' : L^η * L^(1-η) = L := by rw [← rpow_add hl,show η+(1-η) = 1 by ring,rpow_one]
  calc d * L^η = d^η * L^η * d^(1-η) := by rw [mul_right_comm,hd']
       _ ≤ d^η * L^η * L^(1-η) :=
         mul_le_mul_of_nonneg_left (rpow_le_rpow hd he (sub_nonneg.mpr hη')) (by positivity)
       _ = d^η * L := by rw [mul_assoc,hl']

end Flows.Anosov.Relative
