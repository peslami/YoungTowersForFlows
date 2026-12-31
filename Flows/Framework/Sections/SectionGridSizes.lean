module

public import Flows.Framework.Sections.SectionGridOuter
public import Flows.Framework.Cancellation.RelevantWindow

/-! # Choosing the dimension-dependent grid sizes -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)

open Real Filter
open scoped Topology
noncomputable section
namespace Flows.Framework.SectionGrid
namespace Sizes

/-- Side of the coordinate patch. -/
def side (β r : ℝ) := r^(1/2-2*β)
/-- Side of the retained product. -/
def width (β r : ℝ) := r^(1/2-β)
/-- Smallest tested displacement scale. -/
def lower (β r : ℝ) := r^(1/2+3*β/2)
/-- Largest tested displacement scale. -/
def upper (β r : ℝ) := r^(1/2+β/2)

end Sizes
open Sizes

/-- Absorption of a fixed coefficient. -/
theorem absorb (K : ℝ) {p q : ℝ} (h : q < p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, K * r ^ p ≤ r ^ q := by
  filter_upwards [self_mem_nhdsWithin,power_gap K h] with r hr hp
  change 0 < r at hr
  linarith only [hp, rpow_pos_of_pos hr q]

/-- Power of the exceptional area after discarding cubes. -/
theorem discard_power (d : ℕ) {r β a : ℝ} (hr : 0 < r)
    (ha : 9/2*(d:ℝ)*β < a) :
    0 < a-9/2*(d:ℝ)*β ∧
      side β r^(2*d) / (lower β r^d * width β r^d) * r^a =
        r^(a-9/2*(d:ℝ)*β) := by
  refine ⟨sub_pos.mpr ha,?_⟩
  unfold side lower width
  rw [← rpow_mul_natCast hr.le,← rpow_mul_natCast hr.le,← rpow_mul_natCast hr.le,
    ← rpow_add hr,← rpow_sub hr,← rpow_add hr]
  push_cast
  congr 1
  ring

/-- A common exponent before choosing the scale. -/
theorem grid_exponent {d : ℕ} (hd : 0 < d) {κ a : ℝ} (hk : 0 < κ) (ha : 0 < a) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/8 ∧ 9/2*(d:ℝ)*β < a ∧
      1+β/2 < (1/2-2*β)*(2+κ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let β := min (min (1/8) (a / (9*d))) (κ/(20+8*κ))
  have hβ : 0 < β := by unfold β; positivity
  have hs : β ≤ 1/8 := (min_le_left _ _).trans (min_le_left _ _)
  have he : β * (9*d) ≤ a :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  have hp : β * (20+8*κ) ≤ κ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨β,hβ,hs,by linarith only [he,ha],by linarith only [hp,hk,hβ]⟩

end Flows.Framework.SectionGrid
end
