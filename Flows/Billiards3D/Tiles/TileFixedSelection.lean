import Flows.Billiards3D.Tiles.TileDiscardCells
import Flows.Billiards3D.Tiles.TileSelection

/-! # TileFixedSelection -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}
variable {F : Set (Index × Index)}
variable {a β t D ε : ℝ}
variable {κ : ℝ} {H : A.I × A.J → ℝ}

omit [OpensMeasurableSpace M] in
/-- Use the fixed chart of the coded block for the
same exceptional set on all cubes. The coordinate tolerance
allows twice the initial error, as in Proposition 65. -/
theorem Choice.fixed (h : Choice κ a β) (hq : A.Q7In H κ a U 2) (hk : 1 ≤ K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      2*K * side β r ^ (1+κ) ≤ lower β r / 800 ∧
      ∃ E : Set M, MeasurableSet E ∧
        (flat S).real E ≤ (2 + 2*K^a)*r^(a/4) ∧
        ∀ p, cube p (side β r) ⊆ U.target → (∃ z ∈ A.Q \ E, U.coord z ∈ cube p (side β r)) →
          A.SmallCube H U κ (side β r) p ∧
            ∀ w ∈ regular S ∩ U.domain, w ∉ E → U.coord w ∈ cube p (side β r) → w ∈ A.Q := by
  have hu := hq.filled hk
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    h.middle (2*K),h.limit.eventually hu] with r hr hr' hd hs
  obtain ⟨E,he,hm,ht⟩ := hs
  refine ⟨hd,E,he,?_,ht⟩
  change 0 < r at hr
  change r < 1 at hr'
  have hp := (h.powers hr hr'.le).2.1
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hh := hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (by positivity)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

end Flows.Billiards3D.Section.Tiles
