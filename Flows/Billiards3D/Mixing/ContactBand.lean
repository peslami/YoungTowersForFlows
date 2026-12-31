import Flows.Billiards3D.Mixing.ContactEndpoints

/-! # Physical distances and the contact band -/

open Billiard3D Real MeasureTheory Set Filter Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
namespace Tiles.Choice
variable {κ a b r ρ : ℝ}

/-- Comparison of the two exponents with the chart scales. -/
theorem error (h : Choice κ a b) (hr : 0 < r) (hu : r ≤ 1) :
    width b r * side b r ^ (1+κ) ≤ side b r ^ (2+κ) ∧
      side b r ^ (2+κ) ≤ r^(1+2*(b/4)) ∧
      width b r * upper b r = r^(1-2*(b/4)) := by
  have he : 0 < side b r := rpow_pos_of_pos hr _
  have hh := h.powers hr hu
  refine ⟨?_,?_,?_⟩
  · rw [show (2:ℝ)+κ = 1+κ+1 by ring,rpow_add_one he.ne',mul_comm]
    exact mul_le_mul_of_nonneg_left hh.2.2.1 (by positivity)
  · rw [show 1+2*(b/4) = 1+b/2 by ring]
    exact hh.1
  unfold width upper
  rw [← rpow_add hr,show 1/2-b+(1/2+b/2) = 1-2*(b/4) by ring]

/-- The lower band dominates the chart error. -/
theorem below_band (h : Choice κ a b) (hr : 0 < r) (hu : r ≤ 1)
    (hρ : r^(1+b/4) ≤ ρ) :
    width b r * side b r ^ (1+κ) ≤ ρ ∧ side b r ^ (2+κ) ≤ ρ := by
  obtain ⟨h₁,h₂,_⟩ := h.error hr hu
  have he := h₂.trans ((rpow_le_rpow_of_exponent_ge hr hu
    (show 1+b/4 ≤ 1+2*(b/4) by linarith only [h.positive])).trans hρ)
  exact ⟨h₁.trans he,he⟩

/-- The chosen increment lies between the two testing scales. -/
theorem increment_band (h : Choice κ a b) (hr : 0 < r) (hu : r ≤ 1)
    (hl : r^(1+b/4) ≤ ρ) (hh : ρ ≤ r^(1-b/4)) :
    lower b r ≤ ρ / width b r ∧ ρ / width b r ≤ upper b r := by
  have hw : 0 < width b r := rpow_pos_of_pos hr _
  rw [le_div_iff₀ hw,div_le_iff₀ hw]
  unfold lower upper width
  rw [← rpow_add hr,← rpow_add hr]
  exact ⟨(rpow_le_rpow_of_exponent_ge hr hu (by linarith only [h.positive])).trans hl,
    hh.trans (rpow_le_rpow_of_exponent_ge hr hu (by linarith only [h.positive]))⟩

/-- The chart error is absorbed simultaneously over the band. -/
theorem small_band (h : Choice κ a b) (K : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, upper b r < width b r ∧
      ∀ ρ, r^(1+b/4) ≤ ρ → ρ ≤ r^(1-b/4) → 0 < ρ ∧
        4*(ρ / width b r) ≤ width b r ∧ lower b r ≤ ρ / width b r ∧
          10*K^2 * side b r^(2+κ) ≤ ρ/10 := by
  have hp : 1/2-b < 1/2+b/2 := by linarith only [h.positive]
  have hq : 1+b/4 < (1/2-2*b)*(2+κ) := by linarith only [h.positive,h.margin]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    Block.absorb 4 hp,Block.absorb (100*K^2) hq] with r hr hu hs he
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

end Tiles.Choice

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {A : Block S} [MetricSpace A.I] {γ L : ℝ}

namespace Block

/-- Physical distance along the unstable plaque at fixed past. -/
def plaqueDist (A : Block S) [MetricSpace A.I] (x z : A.first.support) (y : A.J) :=
  dist (A.point (x.val,y)) (A.point (z.val,y))

/-- Joint measurability of the physical distance. -/
theorem plaqueDist_meas [OpensMeasurableSpace M] [SecondCountableTopology M] (A : Block S) [MetricSpace A.I] :
    Measurable fun p : A.first.support × A.first.support × A.J =>
      A.plaqueDist p.1 p.2.1 p.2.2 := by
  have hx := A.embedded.measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd.snd :
      Measurable fun p : A.first.support × A.first.support × A.J => (p.1.val,p.2.2))
  have hz := A.embedded.measurable.comp
    ((measurable_subtype_coe.comp measurable_snd.fst).prodMk measurable_snd.snd :
      Measurable fun p : A.first.support × A.first.support × A.J => (p.2.1.val,p.2.2))
  exact hx.dist hz

/-- The displacement on the supported block. -/
def offsetShift (A : Block S) [MetricSpace A.I] (u : A.I) (v : A.J) (U : ℝ)
    (x : A.first.support) (y : A.J) := A.a x.val v y - (A.b y u x.val - U)

/-- The signed displacement equals the circuit.
Both references and the common translation cancel. -/
theorem offset_circuit (h : A.Q2 γ L) (u : A.I) (v : A.J) (U : ℝ)
    (x z : A.first.support) (y t : A.J) :
    displacement (A.offsetShift u v U) x z y t = A.circuit x.val z.val y t := by
  unfold displacement offsetShift circuit
  rw [← a_sub h z.val v y t,← a_sub h x.val v t y,
    ← b_sub h y u x.val z.val U,← b_sub h t u z.val x.val U]
  ring

end Block
end Flows.Billiards3D.Section
