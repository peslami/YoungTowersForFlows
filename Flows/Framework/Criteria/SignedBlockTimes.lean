module

public import Flows.Framework.Criteria.SignedBlockLower

/-! # Positivity of both clocks at all sufficiently large lengths -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.BlockData.Bounds
open Tower Past
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {D : BlockData ψ X Y ι} {k : ℕ}
    (L : D.Bounds k)
include L

/-- Uniform positivity in both directions.
On a prescribed word evaluate the stable sum at its inverse
image of one fixed future. The two endpoint shifts have a
uniform bound independent of the length and the past. -/
theorem long_times :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ x, D.departures.valid x n → 1 ≤ elapsed D.F D.B.timeS n x) ∧
      (∀ w : Fin n → ι, ∀ y, 1 ≤ D.B.wordTime (List.ofFn w) y) := by
  obtain ⟨x₀⟩ := nonempty_of_measure_ne_zero (D.mass.trans_ne one_ne_zero)
  obtain ⟨K,hb⟩ := D.bounded
  have hK := (abs_nonneg _).trans (hb x₀ D.start)
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+2*K+k*(2*K))/L.c)
  refine ⟨m*k,fun n hn => ?_⟩
  have hq := (Nat.le_div_iff_mul_le L.length_pos).mpr hn
  have ht := (div_lt_iff₀ L.positive).mp (hm.trans_le (Nat.cast_le.mpr hq))
  have hs (x) (hx : D.departures.valid x n) :
      1+2*K ≤ elapsed D.F D.B.timeS n x := by
    linarith only [ht,L.elapsed_bound hK hb n x hx]
  refine ⟨fun x hx => (le_add_of_nonneg_right (by positivity)).trans (hs x hx),?_⟩
  intro w y
  let x := D.B.back (List.ofFn w) x₀
  have hx : x ∈ wordStrip D.F D.A (List.ofFn w) := D.strips.word_inside _ _
  have he := word_clock D.clock _ x hx y
  rw [List.length_ofFn] at he
  have hv : D.departures.valid x n := (block_domain _ _ _ _).mp (mem_iUnion.mpr ⟨w,hx⟩)
  linarith only [hs x hv,he,(abs_le.mp (hb (D.F^[n] x) (D.B.prefix (List.ofFn w) y))).2,
    (abs_le.mp (hb x y)).1]

/-- Comparison of counts. If j blocks of length n
are complete, compare with j blocks of length k. For positive j
the remaining (n-k)j departures have nonnegative total time once
the difference of the block lengths is sufficiently large. -/
theorem count_le {N n : ℕ} (hn : k + N ≤ n)
    (hl : ∀ m ≥ N, ∀ x, D.departures.valid x m → 1 ≤ elapsed D.F D.B.timeS m x)
    (hs : ∀ x ∈ ⋃ w, blockStrip D.F D.A n w, 1 ≤ elapsed D.F D.B.timeS n x)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    (D.groupedReturn n 1 one_pos hs).count x t ≤
      (D.groupedReturn k L.c L.positive L.lower).count x t := by
  let R := D.groupedReturn n 1 one_pos hs
  let j := R.count x t
  by_cases hj : j = 0
  · exact hj.le.trans (Nat.zero_le _)
  obtain ⟨hv,he⟩ := (R.greatest x ht).1
  have hx : D.departures.valid x (n*j) := (grouped_valid _ _).mp hv
  have ht' : elapsed D.F D.B.timeS (n*j) x ≤ t := by
    rw [← elapsed_blocks]
    exact he
  have hm : k*j+(n-k)*j = n*j := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  rw [← hm,elapsed_split] at ht'
  have hN : N ≤ (n-k)*j := (show N ≤ n-k by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj))
  have hp := hl _ hN (D.F^[k*j] x) (by
    intro i hi
    change D.F^[i] (D.F^[k*j] x) ∈ _
    rw [← iterate_add_apply]
    exact hx _ (by omega))
  apply ((D.groupedReturn k L.c L.positive L.lower).le_count x ht j).mpr
  refine ⟨(grouped_valid _ _).mpr (fun i hi => hx i (by omega)),?_⟩
  change elapsed (D.F^[k]) (elapsed D.F D.B.timeS k) j x ≤ t
  rw [elapsed_blocks]
  linarith only [ht',hp]

end Flows.Framework.BlockData.Bounds
