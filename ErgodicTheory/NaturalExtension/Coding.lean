module

public import ErgodicTheory.NaturalExtension.NaturalExtension

/-! # Projecting symbolic pasts

Contraction makes the limit independent of the initial stable coordinate.
On an incomplete stable space we use existence almost everywhere with
respect to the symbolic marginal.
-/

@[expose] public section
open MeasureTheory Filter Topology

namespace Flows.Framework.Past
variable {ι X Y : Type*} [MetricSpace Y] {B : BranchData X Y ι} {lam : ℝ}

/-- Contraction in the stable coordinate. The
diameter bound controls the change of initial point. -/
structure StableContraction (B : BranchData X Y ι) (lam : ℝ) : Prop where
  nonneg : 0 ≤ lam
  strict : lam < 1
  diameter : ∀ y v : Y, dist y v ≤ 1
  contracts : ∀ i y v, dist (B.stable i y) (B.stable i v) ≤ lam * dist y v

namespace StableContraction

/-- Contraction along a word. The most recent strip
acts last on the starting point. -/
theorem bound (s : StableContraction B lam) (w : List ι) (y v : Y) :
    dist (B.prefix w y) (B.prefix w v) ≤ lam ^ w.length := by
  induction w with
  | nil => simpa [BranchData.prefix] using s.diameter y v
  | cons i w ih =>
    rw [List.length_cons, pow_succ']
    exact (s.contracts i _ _).trans (mul_le_mul_of_nonneg_left ih s.nonneg)

/-- Independence of the initial point. At a fixed
past a single convergent sequence suffices for every initial point. -/
theorem change_start (s : StableContraction B lam) {u : ℕ → ι} {y z : Y}
    (h : Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z)) (v : Y) :
    Tendsto (fun n => B.prefix (pastWord u n) v) atTop (𝓝 z) := by
  apply h.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one s.nonneg s.strict) (fun _ => dist_nonneg) ?_
  intro n
  simpa [pastWord] using s.bound (pastWord u n) y v

/-- Complete stable space. Changes at successive
lengths are bounded by a summable geometric sequence. -/
theorem complete [CompleteSpace Y] (s : StableContraction B lam) (u : ℕ → ι) (y : Y) :
    ∃ z, Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric lam 1 s.strict
  intro n
  rw [word_succ, one_mul]
  simpa [pastWord, BranchData.prefix, List.foldr_append] using
    s.bound (pastWord u n) y (B.stable (u n) y)

/-- Prepending one strip. Convergence at a past gives
convergence at each extension by one more recent strip. -/
theorem extend (s : StableContraction B lam) {u : ℕ → ι} {y z : Y}
    (h : Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z)) (i : ι) :
    Tendsto (fun n => B.prefix (pastWord (prepend i u) n) y) atTop (𝓝 (B.stable i z)) := by
  have hc : LipschitzWith ⟨lam, s.nonneg⟩ (B.stable i) :=
    LipschitzWith.of_dist_le_mul (s.contracts i)
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [word_prepend]
  exact (hc.continuous.tendsto z).comp h

end StableContraction
end Flows.Framework.Past
