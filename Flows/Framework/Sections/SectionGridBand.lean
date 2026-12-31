module

public import Flows.Framework.Sections.SectionGridPairs

/-! # The contact band and the two testing scales -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)

open Real MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {S : Surface M} {A : Region S}
    {d : ℕ} {K κ e b δ c D C ρ s N β r a : ℝ}
    {U : CoordinatesMap d S K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {u v : Fin d → ℝ} {I : Set A.I} {J : Set A.J} {H : A.I × A.J → ℝ}

/-- Compatibility of the two scale exponents. -/
structure Band (κ β : ℝ) : Prop where
  positive : 0 < β
  small : β ≤ 1/8
  margin : 1+β/2 < (1/2-2*β)*(2+κ)

namespace Band

/-- Smallness of the affine error and the product width. -/
theorem powers (h : Band κ b) (hr : 0 < r) (hu : r ≤ 1) :
    side b r^(2+κ) ≤ r^(1+b/2) ∧ width b r ≤ side b r := by
  unfold side width
  rw [← rpow_mul hr.le]
  exact ⟨rpow_le_rpow_of_exponent_ge hr hu h.margin.le,
    rpow_le_rpow_of_exponent_ge hr hu (by linarith [h.positive])⟩

/-- Comparison of the two exponents with the chart scales. -/
theorem error (h : Band κ b) (hr : 0 < r) (hu : r ≤ 1) :
    width b r * side b r ^ (1+κ) ≤ side b r ^ (2+κ) ∧
      side b r ^ (2+κ) ≤ r^(1+2*(b/4)) ∧
      width b r * upper b r = r^(1-2*(b/4)) := by
  have he : 0 < side b r := rpow_pos_of_pos hr _
  have hh := h.powers hr hu
  refine ⟨?_,?_,?_⟩
  · rw [show (2:ℝ)+κ = 1+κ+1 by ring,rpow_add_one he.ne',mul_comm]
    exact mul_le_mul_of_nonneg_left hh.2 (by positivity)
  · rw [show 1+2*(b/4) = 1+b/2 by ring]
    exact hh.1
  unfold width upper
  rw [← rpow_add hr,show 1/2-b+(1/2+b/2) = 1-2*(b/4) by ring]

/-- The lower band dominates the chart error. -/
theorem below_band (h : Band κ b) (hr : 0 < r) (hu : r ≤ 1)
    (hρ : r^(1+b/4) ≤ ρ) :
    width b r * side b r ^ (1+κ) ≤ ρ ∧ side b r ^ (2+κ) ≤ ρ := by
  obtain ⟨h₁,h₂,_⟩ := h.error hr hu
  have he := h₂.trans ((rpow_le_rpow_of_exponent_ge hr hu
    (show 1+b/4 ≤ 1+2*(b/4) by linarith only [h.positive])).trans hρ)
  exact ⟨h₁.trans he,he⟩

/-- The chosen increment lies between the two testing scales. -/
theorem increment_band (h : Band κ b) (hr : 0 < r) (hu : r ≤ 1)
    (hl : r^(1+b/4) ≤ ρ) (hh : ρ ≤ r^(1-b/4)) :
    lower b r ≤ ρ / width b r ∧ ρ / width b r ≤ upper b r := by
  have hw : 0 < width b r := rpow_pos_of_pos hr _
  rw [le_div_iff₀ hw,div_le_iff₀ hw]
  unfold lower upper width
  rw [← rpow_add hr,← rpow_add hr]
  exact ⟨(rpow_le_rpow_of_exponent_ge hr hu (by linarith only [h.positive])).trans hl,
    hh.trans (rpow_le_rpow_of_exponent_ge hr hu (by linarith only [h.positive]))⟩

/-- The chart error is absorbed simultaneously over the band. -/
theorem small_band (h : Band κ b) (K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, upper b r < width b r ∧
      ∀ ρ, r^(1+b/4) ≤ ρ → ρ ≤ r^(1-b/4) → 0 < ρ ∧
        4*(ρ / width b r) ≤ width b r ∧ lower b r ≤ ρ / width b r ∧
          10*K^2 * side b r^(2+κ) ≤ ρ/10 := by
  have hp : 1/2-b < 1/2+b/2 := by linarith only [h.positive]
  have hq : 1+b/4 < (1/2-2*b)*(2+κ) := by linarith only [h.positive,h.margin]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    absorb 4 hp,absorb (100*K^2) hq] with r hr hu hs he
  change 0 < r at hr
  change r < 1 at hu
  have ht : 0 < upper b r := rpow_pos_of_pos hr _
  change 4 * upper b r ≤ width b r at hs
  refine ⟨by linarith only [ht,hs],?_⟩
  intro ρ hl hh
  obtain ⟨hd,hb⟩ := h.increment_band hr hu.le hl hh
  refine ⟨(rpow_pos_of_pos hr _).trans_le hl,by linarith only [hb,hs],hd,?_⟩
  unfold side
  rw [← rpow_mul hr.le]
  linarith only [he,hl]


end Band
end Flows.Framework.SectionGrid
end
