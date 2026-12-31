module

public import Flows.Framework.Sections.SectionGridSizes

/-! # Power bounds for the exceptional area -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes (side width lower upper)

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d} {κ e L δ b ε : ℝ}
    {w a : ℝ} {H : A.I × A.J → ℝ} {C : ℝ}
    {β t r : ℝ}

/-- Simultaneous inequalities for the inner lattice.
All constants are chosen before the scale. -/
theorem tile_sizes (hd : 0 < d) (K : ℝ) (hβ : 0 < β)
    (hκ : 1+β/2 < (1/2-2*β)*(2+κ)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      lower β r/(200*d) ≤ width β r ∧ d*width β r ≤ side β r ∧
      2*K*side β r^(1+κ) ≤ lower β r/(800*d) ∧
      2*border d K (width β r) ≤ side β r ∧
      2*K*side β r^(1+κ) ≤ upper β r ∧ 2*(K^2+1)*upper β r ≤ width β r := by
  have hx : 1/2-2*β < 1/2-β := by linarith
  have hy : 1/2+3*β/2 < (1/2-2*β)*(1+κ) := by linarith
  have hz : 1/2-β < 1/2+β/2 := by linarith
  have ht : 1/2+β/2 < (1/2-2*β)*(1+κ) := by linarith
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    absorb (d:ℝ) hx,
    absorb (2*(2*K*d+1)) hx,
    absorb (800*d*(2*K)) hy,
    absorb (2*K) ht,
    absorb (2*(K^2+1)) hz]
    with r hr hr' h₁ h₂ h₃ h₄ h₅
  change 0 < r at hr
  change r < 1 at hr'
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_,h₁,?_,?_,?_,h₅⟩
  · exact (div_le_self (by unfold lower; positivity) (by linarith)).trans
      (rpow_le_rpow_of_exponent_ge hr hr'.le (by linarith))
  · unfold side lower
    rw [← rpow_mul hr.le,le_div_iff₀ (by positivity)]
    linarith only [h₃]
  · unfold side width border
    rw [← mul_assoc]
    exact h₂
  · unfold side upper
    rwa [← rpow_mul hr.le]

omit [MetricSpace M] in
/-- The final exponent for the two boundary terms. -/
theorem Region.loss_bound (A : Region S) [IsFiniteMeasure (area S)]
    (d : ℕ) (hK : 1 ≤ K) (hL : 0 < L) (hC : 0 < C) (hβ : 0 < β)
    (hr : 0 < r) (hr' : r ≤ 1) (t : ℝ) :
    A.loss d K L (C*r^t) (width β r) (side β r) (upper β r) ≤
      (C + ((area S).real A.Q)⁻¹ * (outerCost d K L + innerCost d K L)) * r^(min t β) := by
  have hk := zero_lt_one.trans_le hK
  have hQ : 0 < (area S).real A.Q :=
    ENNReal.toReal_pos A.positive.ne' (measure_ne_top _ _)
  have ho : 0 ≤ outerCost d K L := by unfold outerCost; positivity
  have hi : 0 ≤ innerCost d K L := by unfold innerCost massLower; positivity
  rw [loss,add_mul,mul_assoc ((area S).real A.Q)⁻¹,add_mul]
  unfold width side upper
  rw [← rpow_sub hr,← rpow_sub hr]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hr hr' (min_le_left _ _)) hC.le) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hr hr'
      ((min_le_right _ β).trans (by linarith))) ho
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hr hr'
    ((min_le_right _ β).trans (by linarith))) hi

end Flows.Framework.SectionGrid
end

open Set Real MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {K e L : ℝ} {U : CoordinatesMap d S K} {p : Space d}

namespace Region
open Sizes (side width lower)

variable {A : Region S} {a κ β C r : ℝ}

/-- A positive chart scale tending to zero. -/
theorem side_limit (hu : β ≤ 1/8) : Tendsto (side β) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp : 0 < 1/2-2*β := by linarith only [hu]
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc := (Real.continuous_rpow_const hp.le).continuousAt (x := 0)
    simpa only [Real.zero_rpow hp.ne'] using!
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Real.rpow_pos_of_pos hr _

/-- The exponent after paying for discarded cubes. -/
theorem loss_power {t : ℝ} (hl : 0 < L) (ht : 0 < t) (hc : 0 < C)
    (ha : 0 < a) (hb : 0 < β) (hu : β ≤ 1/8) (hg : 9/2*(d:ℝ)*β < a/4)
    (hr : 0 < r) (hr' : r ≤ 1) :
    C*side β r^a + L*side β r^(2*d)/(t*(lower β r^d*width β r^d)) * (C*side β r^a) ≤
      (1+L/t)*C*r^(a/4-9/2*(d:ℝ)*β) := by
  have hh : side β r ^ a ≤ r^(a/4) := by
    unfold side
    rw [← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr'
    nlinarith only [mul_le_mul_of_nonneg_right hu ha.le]
  have hd : 0 < lower β r^d*width β r^d := by unfold lower width; positivity
  have hf : 0 < side β r := by unfold side; positivity
  have hs := Real.rpow_le_rpow_of_exponent_ge hr hr'
    (show a/4-9/2*(d:ℝ)*β ≤ a/4 from sub_le_self _ (by positivity))
  rw [add_mul,one_mul,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hh.trans hs) hc.le) ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hc.le)
    (by positivity : 0 ≤ L*side β r^(2*d)/(t*(lower β r^d*width β r^d)))).trans_eq ?_
  rw [← (discard_power d hr hg).2]
  field_simp

/-- Selection cubes at all sufficiently small scales.
A margin at the current scale suffices. All constants precede the scale. -/
theorem LocalGeometry.select_cells [BorelSpace M] [IsFiniteMeasure (area S)]
    (h : A.LocalGeometry U κ a C) (hS : admissible S ⊆ carrier S)
    (hd : 0 < d) (hk : 1 ≤ K) (hl : 0 < L) (hu : U.Density L)
    (hc : 0 < C) (ha : 0 < a) (hb : 0 < β) (hb' : β ≤ 1/8)
    (hg : 9/2*(d:ℝ)*β < a/4) :
    ∃ C' s : ℝ, 0 < C' ∧ 0 < s ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ x ∈ A.Q, Metric.ball (U.coord x) (2*d*side β r) ⊆ U.target) →
      Nonempty (A.Selection U κ (side β r) L (lower β r) (width β r) (C'*r^s)) := by
  let t := allowance d L K
  have hK := zero_lt_one.trans_le hk
  have ht : 0 < t := by unfold t allowance massLower; positivity
  have hQ : 0 < (area S).real A.Q :=
    ENNReal.toReal_pos A.positive.ne' (measure_ne_top _ _)
  refine ⟨((area S).real A.Q)⁻¹ * ((1+L/t)*C),a/4-9/2*(d:ℝ)*β,by positivity,sub_pos.mpr hg,?_⟩
  filter_upwards [(side_limit hb').eventually h.2,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r he hr hr₁
  change 0 < r at hr
  change r < 1 at hr₁
  obtain ⟨E,hm,hE,hfill,hsmall⟩ := he
  intro hmargin
  have hp : 0 < side β r := by unfold side; positivity
  have hq : 0 < lower β r := by unfold lower; positivity
  have hw : 0 < width β r := by unfold width; positivity
  exact select_fixed hS hd hk hl hu h.1 hp hq hw hmargin hm hfill hsmall (by
    refine le_trans (mul_le_mul_right (add_le_add hE (mul_le_mul_right hE _)) _) ?_
    have hbound := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (loss_power hl ht hc ha hb hb' hg hr hr₁.le) (inv_pos.mpr hQ).le)
    rw [ENNReal.ofReal_mul (inv_pos.mpr hQ).le,ENNReal.ofReal_inv_of_pos hQ,ofReal_measureReal,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L*side β r^(2*d)/(t*(lower β r^d*width β r^d))),
      ← mul_assoc _ ((1+L/t)*C)] at hbound
    exact hbound)

end Region

end Flows.Framework.SectionGrid
end

open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes (side width lower upper)

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d} {κ e L δ b ε : ℝ}
    {w a : ℝ} {H : A.I × A.J → ℝ} {C : ℝ}
    {β t r : ℝ}

/-- The same products with a larger allowance. -/
def Region.Division.withAllowance {c D ε' : ℝ} (T : A.Division U κ e b δ c D w ε)
    (h : ε ≤ ε') : A.Division U κ e b δ c D w ε' :=
  ⟨T.ι,T.I,T.J,T.X,T.Y,T.u,T.v,T.ready,T.disjoint,T.exceptional,T.measurable,
    T.cover,T.close,T.mass.trans (ENNReal.ofReal_le_ofReal h)⟩

/-- The common tiling at every sufficiently small scale.
The coefficient and power in the exceptional mass bound are fixed
before choosing the scale. No separation of the past and future
tests is needed when choosing the outer family. -/
theorem Region.LocalGeometry.tilings [BorelSpace M] [IsFiniteMeasure (area S)] {C₀ : ℝ}
    (h : A.LocalGeometry U κ a C₀) (hμ : area S univ = 1)
    (hr : ∀ᵐ x ∂area S, x ∈ admissible S) (hS : admissible S ⊆ carrier S)
    (hd : 0 < d) (hK : 1 ≤ K) (hL : 0 < L) (hv : U.Density L)
    (hq : A.Density H C) (hC : 1 ≤ C) (hc : 0 < C₀) (ha : 0 < a)
    (hβ : 0 < β) (hs : β ≤ 1/8) (hg : 9/2*(d:ℝ)*β < a/4)
    (hκ : 1+β/2 < (1/2-2*β)*(2+κ))
    (hm : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ A.Q,
      Metric.ball (U.coord x) (2*d*side β r) ⊆ U.target) :
    ∃ c D N s : ℝ, 0 < c ∧ 0 < D ∧ 0 < N ∧ 0 < s ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        Nonempty (A.Division U κ (side β r) (width β r) (lower β r) c D (upper β r) (N*r^s)) := by
  obtain ⟨N,t,hN,ht,hsel⟩ := h.select_cells hS hd hK hL hv hc ha hβ hs hg
  have hQ : 0 < (area S).real A.Q :=
    ENNReal.toReal_pos A.positive.ne' (measure_ne_top _ _)
  have hk := zero_lt_one.trans_le hK
  have hc' := zero_lt_one.trans_le hC
  have hl : 0 < massLower d L K := by unfold massLower; positivity
  have hu : 0 < massUpper d L K := by unfold massUpper; positivity
  have ho : 0 ≤ outerCost d K L := by unfold outerCost; positivity
  have hi : 0 ≤ innerCost d K L := by unfold innerCost massLower; positivity
  refine ⟨massLower d L K / massUpper d L K / C^2,massUpper d L K / massLower d L K * C^2,
    N + ((area S).real A.Q)⁻¹ * (outerCost d K L + innerCost d K L),min t β,
    by positivity,by positivity,by positivity,lt_min ht hβ,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),hm,hsel,tile_sizes hd K hβ hκ]
    with r hr' hu' hm' hsel' hsz
  change 0 < r at hr'
  change r < 1 at hu'
  obtain ⟨B⟩ := hsel' hm'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hsz
  obtain ⟨T⟩ := B.tiling hμ hr hS hK hv hL hq hC hd (by positivity)
    (by unfold side; positivity) (by unfold width; positivity) (by unfold upper; positivity)
    (by unfold lower; positivity) h₁ h₂ h₃ h₄ (w := upper β r) h₅ h₆
  exact ⟨T.withAllowance (A.loss_bound d hK hL hN hβ hr' hu'.le t)⟩

end Flows.Framework.SectionGrid
end
