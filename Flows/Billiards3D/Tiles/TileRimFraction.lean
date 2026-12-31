import Flows.Billiards3D.Tiles.TileFlatRim

/-! # TileRimFraction -/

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

/-- Charge each strip to the flat mass of its
half-open cell. The ratio is uniform in the cell index. -/
theorem rim_fraction [IsFiniteMeasure (flat S)]
    (hk : 0 < K) (hs : 0 ≤ s) (he : 2*s ≤ e) (hp : 0 < e)
    (hl : 0 < l) (hl' : l ≠ ∞) (hr : r ≠ ∞) (i : Index × Index)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (ht : cube (base e i) e ⊆ U.target)
    (hu : onSection U (cube (base e i) e) ⊆ G) :
    (flat S).real (onSection U (cube (base e i) e \ inset (base e i) e s)) ≤
      (8*r.toReal/l.toReal)*(s/e)*(flat S).real (onSection U (cell e i)) := by
  have h₁ := flat_rim hk hs he hr hv ht hu
  have h₂ := (flat_cell hk i hv ht hu).2.1.1
  have h₃ := ENNReal.toReal_mono (measure_ne_top _ _) h₂
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp.le] at h₃
  have h₄ := ENNReal.toReal_pos hl.ne' hl'
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity)))
  exact le_of_eq (by field_simp)

end Flows.Billiards3D.Section.Tiles
