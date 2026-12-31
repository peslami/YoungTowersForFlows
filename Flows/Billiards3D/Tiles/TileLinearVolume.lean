import Flows.Billiards3D.Rectangles.Statement

/-! # TileLinearVolume -/

open Billiard3D Real MeasureTheory Set Metric Module
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Local
variable {K : ℝ}

/-- A uniform inverse bound controls the change
of volume. Compare the inverse image of the unit ball with
the ball whose radius is the common bound. -/
theorem linear_upper (f : Coordinates ≃ₗ[ℝ] Coordinates) (hk : 0 < K)
    (hb : ∀ x, ‖x‖ ≤ K * ‖f x‖) (s : Set Coordinates) :
    volume (f ⁻¹' s) ≤ ENNReal.ofReal (K ^ 4) * volume s := by
  have : (volume : Measure Coordinates).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h : f ⁻¹' ball 0 1 ⊆ ball 0 K := by
    intro x hx
    rw [mem_preimage,mem_ball,dist_zero_right] at hx
    rw [mem_ball,dist_zero_right]
    exact (hb x).trans_lt ((mul_lt_mul_of_pos_left hx hk).trans_eq (mul_one K))
  have ht := measure_mono (μ := volume) h
  rw [Measure.addHaar_preimage_linearEquiv,Measure.addHaar_ball_of_pos _ _ hk,
    show finrank ℝ Coordinates = 4 by simp [Coordinates,Plane]] at ht
  rw [Measure.addHaar_preimage_linearEquiv]
  have hd := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne).mp ht
  exact mul_le_mul_left hd _

end Flows.Billiards3D.Section.Local
