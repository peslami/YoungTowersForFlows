import Flows.Billiards3D.Tiles.TileNearTile

/-! # TileNearFraction -/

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
variable {c : ℝ}

/-- Charge the points near another product
of this cube to the original mass of their own product. -/
theorem nearTile_fraction [IsFiniteMeasure (flat S)]
    (hk : 1 ≤ K) (hb : 0 < b) (hδ : 0 ≤ δ) (hd : δ ≤ b/4)
    (ht : 0 ≤ t) (hs : 2*t ≤ b) (hr : r ≠ ∞) (f : Local K) (hi : fits f p e b i)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (hc : cube p e ⊆ U.target) (hu : onSection U (cube p e) ⊆ G)
    (hU : A.Q ⊆ U.domain) (ht' : K^2*s+δ < t)
    (h : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ y ∈ Prod.snd '' A.patch U p e,
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ δ)
    (hp : 0 < c) (hm : c*b^4 ≤ (flat S).real (A.point '' tile A U p e b X Y i)) :
    (flat S).real (nearTile A U p e b X Y i s) ≤
      (64*r.toReal*K^4/c)*((δ+t)/b)*(flat S).real (A.point '' tile A U p e b X Y i) := by
  have hh := nearTile_subset (i := i) f hk hb hU ht' h
  have hk' := zero_lt_one.trans_le hk
  have hg := seam_mass hk' hb hδ hd ht hs hr f hi hv hc hu
  refine (measureReal_mono hh).trans (hg.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  exact le_of_eq (by field_simp)

end Flows.Billiards3D.Section.Tiles
