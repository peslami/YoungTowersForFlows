import Flows.Billiards3D.Landing.DiskReadyInputs
import Flows.Billiards3D.Landing.HeirPartitionKernels

/-! # Smoothness and strict support of the rescaled kernels -/

open Billiard3D Set Metric
open scoped ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

/-- Margin of the planar kernel.
The support in the unit square has radius at most three halves. -/
theorem tile_margin {x : E2} (hx : tile x ≠ 0) : ‖x‖ ≤ 3/2 := by
  obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hx
  have h₂ := hat_bounds.2.2 _ h₀
  have h₃ := hat_bounds.2.2 _ h₁
  have he := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs] at he
  nlinarith [abs_nonneg (x 0),abs_nonneg (x 1)]

/-- Smooth selected kernels.
The closed support in the plane stays strictly inside the disk. -/
theorem smooth_kernels {δ : ℝ} (hd : 0 < δ) (z : E2) :
    ContDiff ℝ 1 (dilate hat 1 (δ/2) 0) ∧ ContDiff ℝ 1 (dilate tile 2 (δ/2) z) ∧
      tsupport (dilate tile 2 (δ/2) z) ⊆ ball z δ := by
  have hs {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
      (hf : ContDiff ℝ ∞ f) (d : ℕ) (c : X) : ContDiff ℝ 1 (dilate f d (δ/2) c) :=
    contDiff_const.mul ((hf.of_le (by simp)).comp
      (contDiff_const.smul (contDiff_id.sub contDiff_const)))
  refine ⟨hs hat_bounds.1 _ _,hs tile_bounds.1 _ _,?_⟩
  refine Subset.trans ?_ (closedBall_subset_ball (x := z) (show 3*δ/4 < δ by linarith))
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have he := tile_margin (x := (δ/2)⁻¹ • (x-z)) (mul_ne_zero_iff.mp hx).2
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (δ/2)⁻¹),inv_mul_eq_div,
    div_le_iff₀ (half_pos hd)] at he
  rw [mem_closedBall,dist_eq_norm]
  linarith

end Flows.Billiards3D.Front.Rotation.Partition
