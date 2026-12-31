import Flows.Billiards3D.Tiles.TileFilled

/-! # TileSizes -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {κ a β r : ℝ}

/-- The exponent β is β₁ of Lemma 21.4. The reduced
exception exponent is one fourth of the Q7 exponent. -/
structure Choice (κ a β : ℝ) : Prop where
  positive : 0 < (β : ℝ)
  small : β ≤ 1/8
  exception : 9*β < (a:ℝ)/4
  margin : 1+β/2 < (1/2-2*β)*(2+(κ:ℝ))

/-- Side. -/
def side (β r : ℝ) := r^(1/2-2*β)
/-- Width. -/
def width (β r : ℝ) := r^(1/2-β)
/-- Lower. -/
def lower (β r : ℝ) := r^(1/2+3*β/2)
/-- Upper. -/
def upper (β r : ℝ) := r^(1/2+β/2)

/-- Choose the exponent before the side length. -/
theorem choose (hκ : 0 < κ) (ha : 0 < a) : ∃ β, Choice κ a β := by
  let β := min (min (1/8) (a/100)) (κ/(20+8*κ))
  have hβ : 0 < β := by unfold β; positivity
  have hs : β ≤ 1/8 := (min_le_left _ _).trans (min_le_left _ _)
  have he : β ≤ a/100 := (min_le_left _ _).trans (min_le_right _ _)
  have hp : β * (20+8*κ) ≤ κ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨β,hβ,hs,by linarith only [he,ha],by linarith only [hp,hκ,hβ]⟩

namespace Choice

/-- The powers controlling the circuit error
and the enlarged exceptional set at the chart side length. -/
theorem powers (h : Choice κ a β) (hr : 0 < r) (hu : r ≤ 1) :
    side β r ^ (2+κ) ≤ r^(1+β/2) ∧
    side β r ^ a ≤ r^(a/4) ∧
    width β r ≤ side β r ∧ lower β r ≤ upper β r ∧ upper β r ≤ width β r := by
  have hp := h.positive
  have ha : 0 < a := by linarith only [h.exception,hp]
  unfold side width lower upper
  rw [← rpow_mul hr.le,← rpow_mul hr.le]
  refine ⟨rpow_le_rpow_of_exponent_ge hr hu h.margin.le,?_,?_,?_,?_⟩
  · apply rpow_le_rpow_of_exponent_ge hr hu
    nlinarith only [mul_le_mul_of_nonneg_right h.small ha.le]
  all_goals exact rpow_le_rpow_of_exponent_ge hr hu (by linarith only [hp])

/-- A fixed multiple of the position error is smaller
than the shortest testing width, with room for the middle half. -/
theorem middle (h : Choice κ a β) (D : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, D * side β r ^ (1+κ) ≤ lower β r / 800 := by
  have hp : 1/2+3*β/2 < (1/2-2*β)*(1+κ) := by linarith only [h.margin,h.positive]
  filter_upwards [self_mem_nhdsWithin,Block.absorb (800*D) hp] with r hr hd
  change 0 < r at hr
  unfold side lower
  rw [← rpow_mul hr.le]
  linarith only [hd]

end Choice

end Flows.Billiards3D.Section.Tiles
