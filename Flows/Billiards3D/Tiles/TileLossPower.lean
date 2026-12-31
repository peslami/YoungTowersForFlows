import Flows.Billiards3D.Tiles.TileSizes

/-! # TileLossPower -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {κ a β r : ℝ}
variable {K L A B D : ℝ}

namespace Choice

/-- Use a common smaller exponent to absorb
the fixed chart and exceptional constants. -/
def exponent (a β : ℝ) := min (a/4-9*β) β / 2

/-- The exponent is positive and smaller than all
three exponents in the estimate for the uncovered part. -/
theorem exponents (h : Choice κ a β) :
    0 < exponent a β ∧ exponent a β < a/4 ∧ exponent a β < a/4-9*β ∧
      exponent a β < β := by
  unfold exponent
  have hp := h.positive
  have he := h.exception
  have h₀ : 0 < min (a/4-9*β) β := lt_min (by linarith) hp
  have h₁ : min (a/4-9*β) β ≤ a/4-9*β := min_le_left _ _
  have h₂ : min (a/4-9*β) β ≤ β := min_le_right _ _
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The loss from the omitted cells and the
boundary loss satisfy the same power bound at small scales. -/
theorem loss_power (h : Choice κ a β) (A B D K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      A*r^(a/4) + B*r^(a/4-9*β) + D*((5*K*width β r)/side β r) ≤ r^(exponent a β) := by
  obtain ⟨_,ha,hb,hc⟩ := h.exponents
  filter_upwards [self_mem_nhdsWithin,Block.absorb (3*A) ha,Block.absorb (3*B) hb,
    Block.absorb (3*D*5*K) hc] with r hr h₁ h₂ h₃
  change 0 < r at hr
  have he : width β r / side β r = r^β := by
    rw [width,side,← Real.rpow_sub hr,show 1/2-β-(1/2-2*β) = β by ring]
  rw [mul_div_assoc,he]
  linarith only [h₁,h₂,h₃]

/-- Each prescribed multiple of the upper width
eventually fits within a tile. The bound for the sum of
the affine strips has the same exponent as the uncovered part. -/
theorem strip_power (h : Choice κ a β) (K L D : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      2*(5*K*width β r) ≤ side β r ∧ 2*((K^2*L+1)*upper β r) ≤ width β r ∧
      D*(((K^2*L+2)*upper β r)/width β r) ≤ r^(exponent a β) := by
  have hp := h.positive
  have h₀ := h.exponents.2.2.2
  filter_upwards [self_mem_nhdsWithin,
    Block.absorb (2*(5*K)) (show 1/2-2*β < 1/2-β by linarith),
    Block.absorb (2*(K^2*L+1)) (show 1/2-β < 1/2+β/2 by linarith),
    Block.absorb (D*(K^2*L+2)) (show exponent a β < 3*β/2 by linarith)] with r hr h₁ h₂ h₃
  change 0 < r at hr
  rw [← mul_assoc 2 (5*K),← mul_assoc 2 (K^2*L+1)]
  refine ⟨h₁,h₂,?_⟩
  rw [mul_div_assoc,upper,width,← Real.rpow_sub hr,show 1/2+β/2-(1/2-β) = 3*β/2 by ring,
    ← mul_assoc]
  exact h₃

end Choice

end Flows.Billiards3D.Section.Tiles
