import Flows.Billiards3D.Tiles.TileRimVolume
import Flows.Billiards3D.Tiles.TileFiniteCells

/-! # TileFlatRim -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}
variable {F : Set (Index × Index)}
variable {s : ℝ}

/-- The flat mass of a boundary strip in a chart
cube is at most the chart upper bound times its volume. -/
theorem flat_rim (hk : 0 < K) (hs : 0 ≤ s) (he : 2*s ≤ e) (hr : r ≠ ∞)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (ht : cube p e ⊆ U.target) (hu : onSection U (cube p e) ⊆ G) :
    (flat S).real (onSection U (cube p e \ inset p e s)) ≤ r.toReal*(8*s*e^3) := by
  let B := cube p e \ inset p e s
  have hB : MeasurableSet B :=
    (closed_cube _ _).measurableSet.diff (closed_cube _ _).measurableSet
  obtain ⟨hm,hi⟩ := chart_pull hk hB (sdiff_subset.trans ht)
  have hh : onSection U B ⊆ G := fun _ hx => hu ⟨hx.1,hx.2.1⟩
  have h := (hv _ hh hm).2
  dsimp only [onSection] at h
  rw [hi] at h
  have hf : volume B ≠ ∞ := ne_top_of_le_ne_top (by rw [cube_volume]; finiteness)
    (measure_mono (show B ⊆ cube p e from sdiff_subset))
  have hz := ENNReal.toReal_mono (ENNReal.mul_ne_top hr hf) h
  rw [ENNReal.toReal_mul] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left (rim_volume p hs he) ENNReal.toReal_nonneg)

end Flows.Billiards3D.Section.Tiles
