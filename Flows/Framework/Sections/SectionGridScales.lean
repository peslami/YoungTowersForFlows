module

public import Flows.Framework.Sections.SectionGridLayout

/-! # Uniform contact scales in arbitrary dimension -/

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

namespace Region
variable {L B : ℝ}

omit [MetricSpace M] in
/-- A common constant for both contact estimates. -/
theorem common_upper (d : ℕ) (f k g : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ f ≤ C ∧ g ≤ C ∧ pastFactor k ≤ C ∧
      d*k^2+(2*d+1)*k ≤ C ∧ 2*d*k^2+2*k^3 ≤ C := by
  refine ⟨max 1 (max f (max g (max (pastFactor k) (max
    (d*k^2+(2*d+1)*k) (2*d*k^2+2*k^3))))),le_max_left _ _,?_⟩
  simp [le_max_iff]

set_option maxHeartbeats 1200000 in
/-- A single family of products for every increment in the band.
Both the lower mass and the upper coefficient are fixed before the scale. -/
theorem contact_scales [BorelSpace M] (hd : 0 < d) (h : Band κ β)
    (hS : admissible S ⊆ carrier S) (hU : A.Q ⊆ U.domain) (hk : 1 ≤ K)
    (hq : A.Density H B) (hB : 1 ≤ B) (hc : 0 < c) (hs : 0 < s)
    (ht : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Nonempty (A.Division U κ (side β r) (width β r) (lower β r) c D (upper β r) (N*r^s))) :
    ∃ C l : ℝ, Contact.Scales A.shift A.first A.second A.distance C l s (β/4) := by
  obtain ⟨C,hC,hE,hF,hG,hL,hP⟩ := common_upper d (B*N) (10*K^2) ((400*d:ℝ)^d*D/c)
  have : IsFiniteMeasure A.first := ⟨hq.1.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.second := ⟨hq.2.1.trans_lt ENNReal.one_lt_top⟩
  refine ⟨C,min ((c*(1/10)^d)^2) (1/2),
    ⟨hC,by positivity,hs,⟨by linarith only [h.positive],by linarith only [h.small]⟩,
      measurable_distance hk hS hU,fun _ _ _ => dist_nonneg,fun _ _ => dist_self _,?_⟩⟩
  obtain ⟨r₀,hr₀,h₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.and (h.small_band K))
  refine ⟨min 1 r₀,lt_min zero_lt_one hr₀,fun r hr hu _ => ?_⟩
  obtain ⟨hu',hr'⟩ := lt_min_iff.mp hu
  obtain ⟨⟨T⟩,_,hρ⟩ := h₀ (show r ∈ Ioo 0 r₀ from ⟨hr,hr'⟩)
  refine ⟨width β r,range T.box,T.layout hS h hr hu'.le hq hB hE hG hL,?_⟩
  rintro ρ _ ⟨hl,hh⟩ _ ⟨i,rfl⟩
  obtain ⟨hp,h₄,hδ,he⟩ := hρ ρ hl hh
  exact (T.ready i).endpoints hS ⟨0,hd⟩ (rpow_pos_of_pos hr _) hp h₄ hδ
    (h.below_band hr hu'.le hl).1 he hc hF hP

/-- From local geometric tests to the contact criterion. -/
theorem LocalGeometry.scales [BorelSpace M] [IsFiniteMeasure (area S)]
    (h : A.LocalGeometry U κ a C) (hμ : area S univ = 1)
    (hr : ∀ᵐ x ∂area S, x ∈ admissible S) (hS : admissible S ⊆ carrier S)
    (hd : 0 < d) (hK : 1 ≤ K) (hL : 0 < L) (hv : U.Density L)
    (hq : A.Density H B) (hB : 1 ≤ B) (hc : 0 < C) (ha : 0 < a) (hk : 0 < κ)
    (hm : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ A.Q, Metric.ball (U.coord x) (2*d*e) ⊆ U.target) :
    ∃ D l s b : ℝ, Contact.Scales A.shift A.first A.second A.distance D l s b := by
  obtain ⟨β,hβ,hs,hg,hκ⟩ := grid_exponent hd hk (show 0 < a/4 by positivity)
  obtain ⟨c,D,N,t,h₁,_,_,h₂,ht⟩ := h.tilings hμ hr hS hd hK hL hv hq hB hc ha hβ hs hg hκ
    ((side_limit hs).eventually hm)
  obtain ⟨C',l,hh⟩ := contact_scales hd ⟨hβ,hs,hκ⟩ hS h.1 hK hq hB h₁ h₂ ht
  exact ⟨C',l,t,β/4,hh⟩

end Region
end Flows.Framework.SectionGrid
end
