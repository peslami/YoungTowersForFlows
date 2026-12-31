module

public import Flows.Framework.ReturnMaps.AlignmentBounds

/-! # Splitting a geometric estimate

The initial segment is bounded in reverse order, and the infinite
tail is bounded in forward order. Splitting at the upper integer
half gives a uniform estimate for odd as well as even lengths.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}

/-- Two geometric bounds. The forward estimate
alone controls the series when the common length is zero. -/
theorem split_geometric {u : ℕ → ℝ} {N : ℕ}
    (ha : 0 < α) (hs : α < 1) (hc : 0 ≤ C)
    (hf : ∀ j, |u j| ≤ C * α ^ j)
    (hb : ∀ j < N, |u j| ≤ C * α ^ (N-j)) :
    |∑' j, u j| ≤ 2 * C * (1-α)⁻¹ * (Real.sqrt α) ^ N := by
  let m := (N+1)/2
  have hm : m ≤ N := by unfold m; omega
  have he : 2*m ≤ N+1 := by unfold m; omega
  have hl : N ≤ 2*m := by unfold m; omega
  have hp : 0 ≤ C * α ^ m := mul_nonneg hc (pow_nonneg ha.le _)
  have ht := (geometric_sum (u := fun j => u (j+m)) (L := C * α ^ m)
    ha.le hs fun j => by
      rw [mul_assoc,← pow_add,add_comm m j]
      exact hf _).2
  have hi : |∑ j ∈ Finset.range m, u j| ≤ C * α ^ m * (1-α)⁻¹ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← tsum_geometric_of_lt_one ha.le hs,← tsum_mul_left]
    have hsum := (summable_geometric_of_lt_one ha.le hs).mul_left (C * α ^ m)
    refine le_trans ?_ (hsum.sum_le_tsum (Finset.range m)
      (fun j _ => mul_nonneg hp (pow_nonneg ha.le _)))
    rw [← Finset.sum_range_reflect (fun j => C * α ^ m * α ^ j) m]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    refine (hb j (by omega)).trans ?_
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le hs.le (by omega)) hc
  have hw : α ^ m ≤ Real.sqrt α ^ N := by
    have hq := pow_le_pow_of_le_one (Real.sqrt_nonneg α)
      (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hs.le⟩) hl
    rwa [pow_mul,Real.sq_sqrt ha.le] at hq
  rw [← (geometric_sum ha.le hs hf).1.sum_add_tsum_nat_add m]
  refine (abs_add_le _ _).trans ((add_le_add hi ht).trans ?_)
  calc
    _ = 2 * C * (1-α)⁻¹ * α ^ m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by have := sub_pos.mpr hs; positivity)

end MapSection
end Flows.Framework
