import Flows.Billiards3D.Tiles.TileLinearVolume

/-! # TileAffineVolume -/

open Billiard3D Real MeasureTheory Set Metric Module
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Local
variable {K : ℝ}

/-- The affine coordinate change in Q7 affects
volume by at most the fourth power of the common chart bound
in either direction. -/
theorem volume_bounds (f : Local K) (hk : 0 < K) (s : Set Coordinates) :
    volume (f.coord ⁻¹' s) ≤ ENNReal.ofReal (K^4) * volume s ∧
      volume s ≤ ENNReal.ofReal (K^4) * volume (f.coord ⁻¹' s) := by
  have : (volume : Measure Coordinates).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : volume (f.coord ⁻¹' s) = volume (f.linear ⁻¹' s) := by
    have h := measure_preimage_add_right (volume : Measure Coordinates) (-f.origin)
      (f.linear ⁻¹' s)
    simpa only [coord,sub_eq_add_neg,preimage_preimage] using! h
  rw [he]
  refine ⟨linear_upper f.linear hk f.lower s,?_⟩
  have hb (x : Coordinates) : ‖x‖ ≤ K * ‖f.linear.symm x‖ := by
    simpa only [LinearEquiv.apply_symm_apply] using f.upper (f.linear.symm x)
  have ht := linear_upper f.linear.symm hk hb (f.linear ⁻¹' s)
  rwa [show f.linear.symm ⁻¹' (f.linear ⁻¹' s) = s by ext x; simp] at ht

end Flows.Billiards3D.Section.Local
