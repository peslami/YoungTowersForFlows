import Flows.Billiards3D.Mixing.ContactLoss

/-! # Uniform contact estimates for the supported section -/

open Billiard3D Real MeasureTheory Set Filter Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {A : Block S} [MetricSpace A.I] {γ L K κ a β c D H : ℝ}
    {U : Chart S K} {Q : A.I × A.J → ℝ}

/-- A common upper constant for the contact estimates. -/
theorem choose_upper (f g k h : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ f ≤ C ∧ factor g h ≤ C ∧ C₈ k ≤ C ∧
      2*k^2+5*k ≤ C ∧ 2*k^2+2*k^3 ≤ C := by
  refine ⟨max 1 (max f (max (factor g h) (max (C₈ k) (max (2*k^2+5*k) (2*k^2+2*k^3))))),
    le_max_left _ _,?_⟩
  simp [le_max_iff]

set_option maxHeartbeats 1400000 in
/-- All three local contact estimates.
The exponent for the contact criterion is one quarter of the box
exponent. No constant depends on the reference origins or the radii. -/
theorem Tiled.scales [BorelSpace A.I] [SecondCountableTopology A.I]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [IsFiniteMeasure (flat S)]
    (ht : A.Tiled U Q κ a β H c D) (hβ : Choice κ a β) (hc : 0 < c) (hD : 0 < D)
    (h₁ : A.Q1 Q H) (hH : 1 ≤ H) (h₂ : A.Q2 γ L) :
    ∃ C l : ℝ, ∀ (i : A.I) (j : A.J) (t : ℝ),
      Contact.Scales (A.offsetShift i j t) (Support.core A.first) A.second
        A.plaqueDist C l (Choice.exponent a β) (β/4) := by
  let g := c/D/H^2
  have hp := zero_lt_one.trans_le hH
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨C,hC,hE,hF,hG,hB,hP⟩ :=
    choose_upper (H / (flat S).real A.Q) g (10*K^2) (D/c*H^2)
  have : IsFiniteMeasure (Support.core A.first) :=
    ⟨by rw [Support.core_univ,h₁.2.2.1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.second :=
    ⟨by rw [h₁.2.2.2.1]; exact ENNReal.one_lt_top⟩
  refine ⟨C,min ((g/100)^2) (1/2),fun i j t =>
    ⟨hC,by positivity,hβ.exponents.1,⟨by linarith only [hβ.positive],
      by linarith only [hβ.small]⟩,A.plaqueDist_meas,fun _ _ _ => dist_nonneg,
      fun _ _ => dist_self _,?_⟩⟩
  obtain ⟨r₀,hr₀,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.Eventually.and ht (hβ.small_band K))
  refine ⟨min 1 r₀,lt_min zero_lt_one hr₀,fun r hr hu _ => ?_⟩
  obtain ⟨h₀,h₃⟩ := lt_min_iff.mp hu
  obtain ⟨⟨F,P,hf,_,_,hm,hu',hb',_⟩,hs,hrho⟩ := h (show r ∈ Ioo 0 r₀ from ⟨hr,h₃⟩)
  have hb : 0 < width β r := P.side_pos
  have he : 0 < side β r := P.scale
  obtain ⟨he₁,he₂,he₃⟩ := hβ.error hr h₀.le
  have hle := (hβ.powers hr h₀.le).2.2.1
  obtain ⟨hu'',hb''⟩ := P.supported_losses hs he₃
  refine ⟨width β r,range P.supportedBox,
    ⟨hb,Set.countable_range _,?_,?_,P.supported_disjoint,
      exceptional h₁ hH hE hu' hu'',exceptional h₁ hH hE hb' hb'',?_,?_⟩,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨measurable_subtype_coe (hm k).2.2.fst,(hm k).2.2.snd⟩
  · rintro _ ⟨k,rfl⟩
    have hx := ((hm k).2.2.supported A).positive
    have hy := (hm k).2.2.past.positive
    rw [Measure.restrict_apply_univ] at hx hy
    exact ⟨hx,hy⟩
  · rintro _ ⟨k,rfl⟩ x hx z hz y hy w hw
    exact ((hm k).2.2.comparison h₂ i j t he hb hle (he₁.trans he₂) he₂
      hG hB (x:=x) (z:=z) hx hz hy hw).1
  · rintro _ ⟨k,rfl⟩ x hx z hz y hy w hw
    exact ((hm k).2.2.comparison h₂ i j t he hb hle (he₁.trans he₂) he₂
      hG hB (x:=x) (z:=z) hx hz hy hw).2
  rintro ρ _ ⟨hl,hh⟩ _ ⟨k,rfl⟩
  obtain ⟨hρ,h₄,hd,he'⟩ := hrho ρ hl hh
  exact (hm k).2.2.endpoints h₂ i j t hb hρ h₄ hd
    (hβ.below_band hr h₀.le hl).1 he' hg hF hP

end Flows.Billiards3D.Section.Block
