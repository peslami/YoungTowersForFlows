module

public import Flows.Framework.Sections.SectionFlightBounds

/-! # Point separation and the section diameter -/

@[expose] public section
open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Flows.Framework
variable {M S : Type*} [MetricSpace M] {lam K : ℝ}

/-- Separation from positive depths.
The finite test on shrinking two-sided intervals supplies the last
field of the agreement relation on the regular section. -/
theorem SectionAgreement.separated {embed : S → M} (hi : Function.Injective embed)
    {R : ℤ → ℤ → S → S → Prop} (hl : 0 < lam)
    (hd : ∀ n : ℕ, 0 < n → ∀ p q, R (-n) n p q →
      dist (embed p) (embed q) ≤ K * exp (-lam*n)) :
    ∀ p q, (∀ n : ℕ, R (-n) n p q) → p = q := by
  intro p q h
  apply hi
  apply dist_eq_zero.mp
  refine le_antisymm ?_ dist_nonneg
  have ht : Tendsto (fun n : ℕ => K * exp (-lam)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (exp_pos (-lam)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).const_mul K
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← exp_nat_mul,mul_comm (n : ℝ)]
  exact hd n hn p q (h n)

namespace SectionGrid
variable [MeasurableSpace M] {A : Surface M} {d : ℕ} {U : CoordinatesMap d A K}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {R : X × Y → M}
    {T : X → X → Y → Y → ℝ} {κ a C L : ℝ}

/-- Physical diameter of the original product.
Only compactness in the chart and the inverse Lipschitz bound are needed.
No condition at depth zero is used. -/
theorem CoordinatesMap.SmallRectangles.diameter (h : U.SmallRectangles R T κ a C L)
    (hk : 1 ≤ K) (hR : range R ⊆ carrier A) :
    ∃ B : ℝ, ∀ p q, dist (R p) (R q) ≤ B := by
  obtain ⟨D,hD⟩ := h.compact.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨K*(D+D),fun p q => ?_⟩
  have ht (p) : R p ∈ U.domain ∩ carrier A :=
    ⟨h.inside (mem_range_self p),hR (mem_range_self p)⟩
  have hn (p) : ‖U.coord (R p)‖ ≤ D :=
    hD _ (subset_closure (mem_image_of_mem U.coord (mem_range_self p)))
  apply (U.bound _ (ht p) _ (ht q)).2.trans
  exact mul_le_mul_of_nonneg_left ((dist_le_norm_add_norm _ _).trans (add_le_add (hn p) (hn q)))
    (zero_le_one.trans hk)

end SectionGrid
end Flows.Framework
