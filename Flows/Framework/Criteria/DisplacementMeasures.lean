module

public import Flows.Framework.Criteria.SingleBox
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Measures for the single box

The measures in (F5*) can be used unchanged in (F5). We keep the lower
bound and the two weighted endpoint bounds in a common statement so that
only the size condition changes. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

@[expose] public section

namespace Flows.Framework

variable {X Y : Type*}

/-- Triples. The third coordinate is a finite real factor
at least one. No upper bound is imposed. -/
abbrev Triple (X : Type*) := X × X × Set.Ici (1 : ℝ)

/-- Triple measures. Only the restriction of the family
to the distinguished futures is used. -/
abbrev TripleMeasures (X : Type*) [MeasurableSpace X] := X → Measure (Triple X)

/-- Small dyadic scales. The cutoff is uniform in all
quantifiers inside the predicate. -/
def SmallDyadic (P : ℝ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → (∃ n : ℕ, r = (1 / 2 : ℝ)^n) → P r

/-- Uniformity in the band. For small enough outer scale,
every dyadic scale in the band is below the original cutoff. -/
theorem SmallDyadic.band {P : ℝ → Prop} {β : ℝ} (hβ : β < 1) (h : SmallDyadic P) :
    SmallDyadic fun r => ∀ ρ : ℝ, (∃ n : ℕ, ρ = (1 / 2 : ℝ)^n) →
      ρ ∈ Icc (r ^ (1 + β)) (r ^ (1 - β)) → P ρ := by
  obtain ⟨δ, hδ, hp⟩ := h
  have hpos : 0 < 1 - β := sub_pos.mpr hβ
  have hc := Real.continuousAt_rpow_const 0 (1 - β) (.inr hpos.le)
  have hlim : Tendsto (fun r : ℝ => r ^ (1 - β)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, Real.zero_rpow hpos.ne'] using hc
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨ε, hε, fun r hr hrε _ ρ hρ hband => hp ρ ?_ ?_ hρ⟩
  · exact (Real.rpow_pos_of_pos hr _).trans_le hband.1
  · exact lt_of_le_of_lt hband.2 (hε' (by simpa [Real.dist_eq, abs_of_pos hr] using hrε))

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Common measure estimates. For each fixed future
\`z\`, integrate over triples and two pasts against the product of \`σ z\` and
two copies of the normalized stable measure \`νJ\`. The weights in \`W\` use
the same triple measures and constants. -/
structure EndpointBounds (s : X → Y → ℝ) (νI : Measure X) (νJ : Measure Y)
    (Z : Set X) (W : Set (X → ℝ≥0∞)) (C c γ ρ : ℝ) (σ : TripleMeasures X) : Prop where
  measurable : ∀ A : Set (Triple X), MeasurableSet A → Measurable fun z : Z => σ z.1 A
  mass : ∀ᵐ z ∂νI.restrict Z, σ z univ = 1
  lower : ∀ᵐ z ∂νI.restrict Z, ENNReal.ofReal c ≤
    ((σ z).prod (νJ.prod νJ)) {p | c * ρ ≤
      |displacement s p.1.1 p.1.2.1 p.2.1 p.2.2|}
  first : ∀ w ∈ W, ∀ A : Set X, MeasurableSet A → ∀ t : ℝ, 1 ≤ t →
    (∫⁻ z in Z, w z * σ z {p | p.1 ∈ A ∧ t ≤ (p.2.2 : ℝ)} ∂νI) ≤
      ENNReal.ofReal (C * t ^ (-2 * γ)) * ∫⁻ x in A, w x ∂νI
  second : ∀ w ∈ W, ∀ A : Set X, MeasurableSet A →
    (∫⁻ z in Z, w z * σ z {p | p.2.1 ∈ A} ∂νI) ≤
      ENNReal.ofReal C * ∫⁻ x in A, w x ∂νI

variable [MetricSpace Y]

/-- Single-box displacement at one scale. In (F5*)
the same full-measure set of triples works for all pairs of pasts. -/
def StarSize (s : X → Y → ℝ) (νI : Measure X) (Z : Set X)
    (η C ρ : ℝ) (σ : TripleMeasures X) : Prop :=
  ∀ᵐ z ∂νI.restrict Z, ∀ᵐ p ∂σ z, ∀ y v : Y,
    |displacement s z p.1 y v| ≤ C * ρ * (p.2.2 : ℝ) * dist y v ^ η ∧
    |displacement s p.1 p.2.1 y v| ≤ C * ρ * dist y v ^ η

/-- Gauge size in (F5)(a). The stable argument is
explicit, even when the gauge is constant in that coordinate. -/
def GaugeSize (D : X → X → Y → ℝ≥0∞) (νI : Measure X) (Z : Set X)
    (C ρ : ℝ) (σ : TripleMeasures X) : Prop :=
  ∀ᵐ z ∂νI.restrict Z, ∀ᵐ p ∂σ z, ∀ y : Y,
    D z p.1 y ≤ ENNReal.ofReal (C * ρ * (p.2.2 : ℝ)) ∧
    D p.1 p.2.1 y ≤ ENNReal.ofReal (C * ρ)

omit [MeasurableSpace Y] in
/-- Transfer of the two size bounds. No new exceptional
set is needed when the supremum over the pasts is taken. -/
theorem StarSize.gaugeSize {s : X → Y → ℝ} {νI : Measure X} {Z : Set X}
    {η C ρ : ℝ} {σ : TripleMeasures X} (h : StarSize s νI Z η C ρ σ) :
    GaugeSize (fun x x' (_ : Y) => singleGauge s η x x') νI Z C ρ σ := by
  apply h.mono
  intro z hz
  apply hz.mono
  intro p hp _
  have hd : ∀ y v : Y, 0 ≤ dist y v ^ η := fun _ _ => Real.rpow_nonneg dist_nonneg _
  have hh := gauge_pair (magnitude s) (powerDist η) (powerDist_ne η)
    (fun _ _ => ENNReal.ofReal_ne_top) z p.1 p.2.1 (ENNReal.ofReal (C * ρ))
    (ENNReal.ofReal (p.2.2 : ℝ))
  have hf : 0 ≤ (p.2.2 : ℝ) := zero_le_one.trans p.2.2.property
  rw [ENNReal.ofReal_mul' hf]
  apply hh
  intro y v
  obtain ⟨h₁,h₂⟩ := hp y v
  constructor
  · simpa only [magnitude, powerDist, ENNReal.ofReal_mul' (hd y v),
      ENNReal.ofReal_mul' hf] using ENNReal.ofReal_le_ofReal h₁
  · simpa only [magnitude, powerDist, ENNReal.ofReal_mul' (hd y v)] using
      ENNReal.ofReal_le_ofReal h₂

/-- Single-box input. These are the conditions in (F5*)
at the fixed positive exponent \`η\` and constants \`C\`, \`c\`, \`γ\`. -/
def F5Star (s : X → Y → ℝ) (νI : Measure X) (νJ : Measure Y) (Z : Set X)
    (W : Set (X → ℝ≥0∞)) (η C c γ : ℝ) : Prop :=
  SmallDyadic fun ρ => ∃ σ : TripleMeasures X,
    EndpointBounds s νI νJ Z W C c γ ρ σ ∧ StarSize s νI Z η C ρ σ

/-- Displacement on the full box. The family of measures
may vary with the inner scale. The gauge is fixed throughout the band. -/
def FullBoxF5 (s : X → Y → ℝ) (νI : Measure X) (νJ : Measure Y) (Z : Set X)
    (W : Set (X → ℝ≥0∞)) (D : X → X → Y → ℝ≥0∞) (β C c γ : ℝ) : Prop :=
  SmallDyadic fun r => ∀ ρ : ℝ, (∃ n : ℕ, ρ = (1 / 2 : ℝ)^n) →
    ρ ∈ Icc (r ^ (1 + β)) (r ^ (1 - β)) → ∃ σ : TripleMeasures X,
      EndpointBounds s νI νJ Z W C c γ ρ σ ∧ GaugeSize D νI Z C ρ σ

/-- All clauses of (F5). The product measure and both
endpoint integrals are unchanged. -/
theorem F5Star.fullBox {s : X → Y → ℝ} {νI : Measure X} {νJ : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {η β C c γ : ℝ}
    (h : F5Star s νI νJ Z W η C c γ) (hβ : β < 1) :
    FullBoxF5 s νI νJ Z W (fun x x' _ => singleGauge s η x x') β C c γ := by
  obtain ⟨δ,hδ,hs⟩ := SmallDyadic.band hβ h
  refine ⟨δ,hδ,fun r hr hrδ hd ρ hρ hb => ?_⟩
  obtain ⟨σ,he,hg⟩ := hs r hr hrδ hd ρ hρ hb
  exact ⟨σ,he,hg.gaugeSize⟩

end Flows.Framework
