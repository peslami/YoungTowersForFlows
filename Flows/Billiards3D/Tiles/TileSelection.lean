import Flows.Billiards3D.Tiles.TileDiscard

/-! # TileSelection -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {κ a β r : ℝ}

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K : ℝ}

/-- The chart scales approach zero through positive values. -/
theorem Choice.limit (h : Choice κ a β) : Tendsto (side β) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp : 0 < 1/2-2*β := by linarith only [h.small]
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc := (Real.continuous_rpow_const hp.le).continuousAt (x := 0)
    simpa only [Real.zero_rpow hp.ne'] using!
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Real.rpow_pos_of_pos hr _

/-- A single chart and one exceptional set for all
the cubes at each sufficiently small scale of Lemma 21.4. -/
theorem Choice.selection (h : Choice κ a β) (hq : A.Q7 H κ a K 2) (hk : 1 ≤ K) :
    ∃ U : Chart S K, A.Q ⊆ U.domain ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      K * side β r ^ (1+κ) ≤ lower β r / 800 ∧
      ∃ E : Set M, MeasurableSet E ∧
        (flat S).real E ≤ (2 + 2*K^a)*r^(a/4) ∧
        ∀ p, cube p (side β r) ⊆ U.target → (∃ z ∈ A.Q \ E, U.coord z ∈ cube p (side β r)) →
          A.SmallCube H U κ (side β r) p ∧
            ∀ w ∈ regular S ∩ U.domain, w ∉ E → U.coord w ∈ cube p (side β r) → w ∈ A.Q := by
  obtain ⟨U,hU,hu⟩ := hq.filled hk
  refine ⟨U,hU,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    h.middle K,h.limit.eventually hu] with r hr hr' hd hs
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
