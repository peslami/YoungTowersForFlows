import Flows.Billiards3D.Tiles.TileInset

/-! # TileRimVolume -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {e b : ℝ}
variable {p x y : Coordinates} {s t : ℝ}

/-- The volume lost at the four pairs of faces
is at most eight times the margin times the cube of the side. -/
theorem rim_volume (p : Coordinates) (hs : 0 ≤ s) (he : 2*s ≤ e) :
    volume.real (cube p e \ inset p e s) ≤ 8*s*e^3 := by
  have hp : 0 ≤ e := (by positivity : 0 ≤ 2*s).trans he
  have hf : volume (cube p e) ≠ ∞ := by rw [cube_volume]; finiteness
  rw [measureReal_sdiff (inset_subset hs) (closed_cube _ _).measurableSet hf,
    measureReal_def,measureReal_def,inset,cube_volume,cube_volume,
    ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr he)]
  calc
    e^4 - (e-2*s)^4 = 8*s*e^3 - 8*s^2 * ((e-s)^2 + (e-s)^2 + e^2) := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

end Flows.Billiards3D.Section.Tiles
