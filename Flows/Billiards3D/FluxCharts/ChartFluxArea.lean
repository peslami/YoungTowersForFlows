import Flows.Billiards3D.FluxCharts.ChartFluxCone

/-! # Uniform comparison of sphere area and plane area in a gnomonic cap -/
open Billiard3D Real MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable (F G : Frame) {c : E3} {r : ℝ} {y : Plane}
open Curvature
variable {S : Set Plane}

theorem cone_slices (hs : MeasurableSet S) :
    Billiard3D.area (cap F '' S) = 3 * ∫⁻ t, volume (slice F S t) := by
  have hm := sector_measurable ((cap_emb F).measurableSet_image' hs)
  rw [cone_area F hs]
  congr 1
  conv_lhs => rw [← axial F,Frame.axialVolume,Measure.map_apply F.axialMap.continuous.measurable hm,
    Measure.prod_apply_symm (hm.preimage F.axialMap.continuous.measurable)]
  rfl

theorem cap_upper (hs : MeasurableSet S) :
    Billiard3D.area (cap F '' S) ≤ 3 * volume S := by
  rw [cone_slices F hs]
  apply mul_le_mul_right
  have ht : (∫⁻ t in Ioo (0:ℝ) 1, volume S) = volume S := by
    rw [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]
  rw [← ht,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro t
  by_cases h : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem h]
    refine (measure_mono (show slice F S t ⊆ t • S from fun _ hy => (slice_upper F hy).2)).trans ?_
    rw [Measure.addHaar_smul_of_nonneg volume h.1.le]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ h.1.le h.2.le))
  have he : slice F S t = ∅ := eq_empty_of_forall_notMem fun _ hy => h (slice_upper F hy).1
  simp [he]

theorem cap_lower (hs : MeasurableSet S) (hS : ∀ u ∈ S, ‖u‖ ≤ 1) :
    ENNReal.ofReal (3/64) * volume S ≤ Billiard3D.area (cap F '' S) := by
  rw [cone_slices F hs]
  have ht : ENNReal.ofReal (3/64) * volume S =
      3 * ∫⁻ _t in Ioo (1/4:ℝ) (1/2), ENNReal.ofReal (1/16) * volume S := by
    rw [setLIntegral_const, Real.volume_Ioo, mul_right_comm _ (volume S),← mul_assoc,← mul_assoc]
    congr 1
    rw [show (3/64:ℝ) = 3 * (1/16) * (1/2-1/4) by norm_num,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [ht,← lintegral_indicator measurableSet_Ioo]
  apply mul_le_mul_right
  apply lintegral_mono
  intro t
  by_cases h : t ∈ Ioo (1/4:ℝ) (1/2)
  · rw [indicator_of_mem h]
    have hp : 0 < t := lt_trans (by norm_num) h.1
    refine le_trans ?_ (measure_mono (slice_lower F hS ⟨hp,h.2⟩))
    rw [Measure.addHaar_smul_of_nonneg volume hp.le,show Module.finrank ℝ Plane = 2 by simp [Plane]]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith only [h.1])) _
  rw [indicator_of_notMem h]
  exact zero_le

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
