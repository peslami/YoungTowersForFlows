import Flows.Billiards3D.Tiles.TileNearFace
import Flows.Billiards3D.Tiles.TileSliceVolume

/-! # TileSeamMass -/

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
variable {t : ℝ} {i : Index × Index}

/-- Points of the section near one of the
affine faces are tested in the original chart domain. -/
def seam (U : Chart S K) (f : Local K) (b δ t : ℝ) (i : Index × Index) :=
  onSection U (f.coord ⁻¹' (inset (base b i) b (-δ) \ inset (base b i) b t))

/-- For a retained product, the doubled square
test puts its entire strip inside the original closed cube. -/
theorem seam_mass (hk : 0 < K) (hb : 0 < b) (hδ : 0 ≤ δ) (hd : δ ≤ b/4)
    (ht : 0 ≤ t) (hs : 2*t ≤ b) (hr : r ≠ ∞) (f : Local K) (hi : fits f p e b i)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (hc : cube p e ⊆ U.target) (hu : onSection U (cube p e) ⊆ G) :
    (flat S).real (seam U f b δ t i) ≤ r.toReal * K^4 * (64*(δ+t)*b^3) := by
  let D := inset (base b i) b (-δ) \ inset (base b i) b t
  have hm : MeasurableSet D :=
    (closed_cube _ _).measurableSet.diff (closed_cube _ _).measurableSet
  have hh : f.coord ⁻¹' D ⊆ cube p e := by
    intro x hx
    exact inset_subset (mul_pos hk hb).le
      (hi (inset_wide (base b i) hb hd hx.1))
  have hf : volume D ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (show D ⊆ inset (base b i) b (-δ) from sdiff_subset))
    rw [inset,cube_volume]
    finiteness
  have h := (section_bounds hk f hv hc hu hm hh).2.trans
    (mul_le_mul_right (f.volume_bounds hk D).1 r)
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ K^4),
    ← mul_assoc] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (affine_strip (base b i) hb hδ hd ht hs)
    (by positivity))

end Flows.Billiards3D.Section.Tiles
