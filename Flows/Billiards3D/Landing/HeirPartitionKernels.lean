import Flows.Billiards3D.Landing.HeirPartitionScale

/-! # Simultaneous kernels for smoothing a disk -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

/-- Increasing the common constant. -/
theorem enlarge {X : Type} [MetricSpace X] {f : X → ℝ} {B C : ℝ}
    (hf : HolderControl f 1 B) (hb : B ≤ C) : HolderControl f 1 C :=
  ⟨hf.nonneg.trans hb,fun x => (hf.bound x).trans hb,
    fun x y => (hf.variation x y).trans (mul_le_mul_of_nonneg_right hb (by positivity))⟩

/-- Normalized kernels.
The layer width and the angular scale are independent.
All constants are fixed before the center and scales. -/
theorem kernels : ∃ C > 0, ∀ {δ e : ℝ}, 0 < δ → δ ≤ 1 → 0 < e → e ≤ 1 →
    ∀ z, Kernels z δ e C (dilate tile 2 (δ/2) z) (dilate tile 2 (e/2) 0)
      (dilate hat 1 (δ/2) 0) := by
  obtain ⟨B,hB,hp⟩ := control (d := 2) tile_bounds.1 tile_bounds.2.2
  have hu : ∀ x, hat x ≠ 0 → ‖x‖ < 2 :=
    fun x hx => by rw [Real.norm_eq_abs]; linarith [hat_bounds.2.2 x hx]
  obtain ⟨D,hD,hc⟩ := control (d := 1) hat_bounds.1 hu
  refine ⟨B+D,by positivity,?_⟩
  intro δ e hd hd' he he' z
  have ht {r : ℝ} := unit (r := r) (d := 2) tile_bounds.1 tile_bounds.2.1 tile_mass finrank_euclideanSpace_fin
  refine ⟨ht (half_pos hd) z,ht (half_pos he) 0,
    unit hat_bounds.1 hat_bounds.2.1 hat_mass (by simp) (half_pos hd) 0,
    enlarge (hp δ hd hd' z) (by gcongr; linarith),
    enlarge (hp e he he' 0) (by gcongr; linarith),
    enlarge (hc δ hd hd' 0) (by gcongr; linarith),?_,?_,?_⟩
  · intro x hx
    simpa [mem_ball,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),two_mul] using support tile_bounds.2.2 (half_pos hd) hx
  · intro x hx
    simpa [two_mul] using (support tile_bounds.2.2 (half_pos he) hx).le
  intro x hx
  simpa [two_mul] using (support hu (half_pos hd) hx).le

end Flows.Billiards3D.Front.Rotation.Partition
