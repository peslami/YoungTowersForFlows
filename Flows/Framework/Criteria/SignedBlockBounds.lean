module

public import Flows.Framework.Criteria.SignedBlockTimes

/-! # Elapsed-time estimates for all sufficiently long blocks -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.BlockData
open Tower Past
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (D : BlockData ψ X Y ι) {k : ℕ}

/-- All sufficiently large lengths.
The two backward estimates depend only on the origins.
The comparison of forward counts permits the original rate
and multiplicative constant at every sufficiently large length. -/
theorem eventually_bounds (L : D.Bounds k) :
    ∀ᶠ n : ℕ in atTop, Nonempty (D.Bounds n) := by
  obtain ⟨N,hN⟩ := L.long_times
  filter_upwards [eventually_ge_atTop (k+N)] with n hn
  obtain ⟨hl,hu⟩ := hN n (by omega)
  have hs : ∀ x ∈ ⋃ w, blockStrip D.F D.A n w, 1 ≤ elapsed D.F D.B.timeS n x :=
    fun x hx => hl x ((block_domain _ _ _ _).mp hx)
  have hp := D.distortion.factor.le
  have hle := (pow_le_pow_of_le_one hp D.distortion.strict.le
    (show k ≤ n by omega)).trans L.dominates
  refine ⟨1,one_pos,hs,hu,L.rate,hle,L.strict,L.L,L.constant,L.regular,L.distortion,?_,
    L.estimates.unstable,L.estimates.shift⟩
  intro g hg x y v t ht
  exact (L.estimates.stable g hg x y v t ht).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ((pow_nonneg hp k).trans L.dominates) L.strict.le
        (L.count_le hn (fun m hm => (hN m hm).1) hs x ht))
      (zero_le_one.trans L.constant))

end Flows.Framework.BlockData
