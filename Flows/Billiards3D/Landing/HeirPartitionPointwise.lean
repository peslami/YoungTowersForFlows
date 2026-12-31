import Flows.Billiards3D.Landing.HeirPartitionLocal

/-! # Pointwise estimates after summing the selected disks -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {δ R B N : ℝ} {f g : E3 × E3 → ℝ} {z x : E2}
  {s : Finset E2} {m : E2 → E2 → ℝ}

namespace Prepared
variable (a : Prepared P ℓ F h δ R B N f s m)
include a

/-- Weight bound on the graph. -/
theorem bound_on (hx : x ∈ ℓ.D) : |f (ℓ.phase x)| ≤ N := by
  simpa using a.weight.bound ⟨ℓ.phase x,mem_image_of_mem ℓ.phase hx⟩

/-- Mass majorant. -/
theorem mass_point (hx : x ∈ ℓ.D) :
    (∑ z ∈ s, |coeff F ℓ f δ z| * pull F ℓ (m z) x) ≤ cost P B N + N := by
  let b (z : E2) := (δ/2)^2*m z (project F ℓ x)
  have hb (z) (hz : z ∈ s) : 0 ≤ b z :=
    mul_nonneg (sq_nonneg _) ((a.unit z hz).nonneg _)
  have hp := pos a.plane a.std (mem_image_of_mem (project F ℓ) hx)
  have hh : 0 ≤ ∑ z ∈ s, b z := Finset.sum_nonneg hb
  have hl := mul_le_of_le_one_right a.cost_nonneg (rpow_le_one a.width.le a.small P.γ_pos.le)
  refine le_trans ?_ (add_le_add ((a.sum_error hx).trans hl)
    ((mul_le_mul_of_nonneg_right (a.bound_on hx) hh).trans
      (mul_le_of_le_one_right a.weight.nonneg (a.cover.le _ hx))))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  have h₁ : 0 ≤ pull F ℓ (m z) x := div_nonneg ((a.unit z hz).nonneg _) hp.le
  nth_rw 1 [← abs_of_nonneg h₁]
  rw [← abs_mul]
  have h₂ := abs_sub_le (coeff F ℓ f δ z * pull F ℓ (m z) x) (f (ℓ.phase x)*b z) 0
  rw [sub_zero,sub_zero,abs_mul (f (ℓ.phase x)) (b z),abs_of_nonneg (hb z hz)] at h₂
  exact h₂

/-- Pointwise signed error.
A missing part of the partition incurs a loss only in the boundary layer. -/
theorem error_point (hx : x ∈ ℓ.D) :
    |f (ℓ.phase x) - ∑ z ∈ s, coeff F ℓ f δ z * pull F ℓ (m z) x| ≤
      cost P B N * δ^P.γ + (ℓ.layer ((R+1)*δ)).indicator (fun _ => N) x := by
  let b (z : E2) := (δ/2)^2*m z (project F ℓ x)
  rw [abs_sub_comm]
  refine (abs_sub_le _ (f (ℓ.phase x) * ∑ z ∈ s, b z) _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (a.sum_error hx)
  by_cases he : x ∈ ℓ.layer ((R+1)*δ)
  · rw [indicator_of_mem he,abs_sub_comm,← mul_one_sub,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (a.cover.le _ hx))]
    refine (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ ?_)).trans (a.bound_on hx)
    exact Finset.sum_nonneg fun z hz => mul_nonneg (sq_nonneg _) ((a.unit z hz).nonneg _)
  rw [indicator_of_notMem he,show (∑ z ∈ s, b z) = 1 from a.cover.eq _ hx he,
    mul_one,sub_self,abs_zero]

end Prepared

end Flows.Billiards3D.Front.Rotation.Partition
