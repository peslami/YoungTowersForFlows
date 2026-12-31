import Flows.Billiards3D.Tiles.TileLossPower
import Flows.Billiards3D.Tiles.TileSelection

/-! # TileLayoutSizes -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {κ a β r : ℝ}
variable {K L A B D : ℝ}

namespace Choice

/-- The ratio of the upper width to the side of
a product is bounded by the common power for every scale up
to one. -/
theorem upper_ratio (h : Choice κ a β) (hr : 0 < r) (hu : r ≤ 1) :
    upper β r / width β r ≤ r^(exponent a β) := by
  rw [upper,width,← Real.rpow_sub hr]
  exact Real.rpow_le_rpow_of_exponent_ge hr hu
    (by linarith only [h.positive,h.exponents.2.2.2])

/-- For small scales each side and each permitted
error satisfy the size restrictions of the two comparisons. -/
theorem layout_sizes (h : Choice κ a β) (K R : ℝ) (hp : 0 < R) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 ∧ 0 < side β r ∧ side β r ≤ 1 ∧
      side β r < R ∧ 0 < lower β r ∧ lower β r ≤ upper β r ∧ upper β r ≤ width β r ∧
      2*(5*K*width β r) ≤ side β r := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    h.limit (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)),
    h.strip_power K 0 0] with r hr hu hR hs
  change 0 < r at hr
  change r < 1 at hu
  have he : side β r ≤ 1 :=
    Real.rpow_le_one hr.le hu.le (by linarith only [h.small])
  exact ⟨hr,hu.le,Real.rpow_pos_of_pos hr _,he,hR,Real.rpow_pos_of_pos hr _,
    (h.powers hr hu.le).2.2.2.1,(h.powers hr hu.le).2.2.2.2,hs.1⟩

end Choice

end Flows.Billiards3D.Section.Tiles
