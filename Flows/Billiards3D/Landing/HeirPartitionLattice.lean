import Flows.Billiards3D.Landing.HeirPartitionKernels

/-! # Finite lattice translates on a bounded region -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

/-- Telescoping translates.
A finite integer interval covers the prescribed coordinate range. -/
theorem line_sum (N : ℕ) (x : ℝ) (hx : |x| ≤ N) :
    ∑ i ∈ Finset.range (2*N+1), hat (x - (i - (N:ℝ))) = 1 := by
  let f (i : ℕ) := smoothTransition (x - (i - (N:ℝ)) + 1)
  have he (i : ℕ) : hat (x - (i - (N:ℝ))) = f i - f (i+1) := by
    unfold hat f
    rw [Nat.cast_add,Nat.cast_one]
    ring_nf
  simp_rw [he]
  rw [Finset.sum_range_sub',show f 0 = 1 from smoothTransition.one_of_one_le
    (by push_cast; linarith [(abs_le.mp hx).1]),show f (2*N+1) = 0 from
    smoothTransition.zero_of_nonpos (by push_cast; linarith [(abs_le.mp hx).2]),sub_zero]

/-- Square mesh.
The integer origin is shifted to the middle of the index square. -/
def center (r : ℝ) (N : ℕ) (ij : ℕ × ℕ) : E2 :=
  WithLp.toLp 2 ![r*(ij.1 - (N:ℝ)),r*(ij.2 - (N:ℝ))]

/-- Distinct mesh points. -/
theorem distinct {r : ℝ} (hr : 0 < r) (N : ℕ) : Function.Injective (center r N) := by
  intro i j hij
  have h₀ := congrArg (fun x : E2 => x 0) hij
  have h₁ := congrArg (fun x : E2 => x 1) hij
  simp [center,mul_right_inj' hr.ne'] at h₀ h₁
  exact Prod.ext h₀ h₁

/-- Finite partition of unity.
A square of centers covers the Euclidean ball of the indicated radius. -/
theorem lattice {r : ℝ} (hr : 0 < r) (N : ℕ) (x : E2) (hx : ‖x‖ ≤ r*N) :
    let s := Finset.range (2*N+1)
    ∑ z ∈ (s ×ˢ s).image (center r N), r^2 * dilate tile 2 r z x = 1 := by
  classical
  intro s
  have h (i : Fin 2) : |x i / r| ≤ N := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hx
  rw [Finset.sum_image (distinct hr N).injOn,Finset.sum_product]
  have he (i j : ℕ) : r^2 * dilate tile 2 r (center r N (i,j)) x =
      hat (x 0 / r - (i - (N:ℝ))) * hat (x 1 / r - (j - (N:ℝ))) := by
    rw [dilate,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,tile]
    simp [center,smul_eq_mul]
    congr 2 <;> field_simp
  unfold s
  simp_rw [he,← Finset.mul_sum,line_sum N _ (h 1),mul_one]
  exact line_sum N _ (h 0)

end Flows.Billiards3D.Front.Rotation.Partition
