module

public import Flows.Anosov.Equilibrium.AppendixStrongProduct

/-! # A measured atlas from three local product formulas -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ : Measure M} {U : Passage.Box A} {φ : M → ℝ} {P c α K : ℝ}
    {ν σ : Measure ℝ}

/-- Local plaque measures.
The potential, pressure and normalization are fixed before the chart is chosen.
The extra comparison applies to one center arc for each geometric potential. -/
def LocalProducts (A : Flow M) (μ : Measure M) (φ : M → ℝ) (P : ℝ)
    (L : Measure ℝ → Measure ℝ → Set ℝ → Prop) :=
  ∃ c α K : ℝ, 0 < c ∧ HolderControl φ α K ∧ (0 < α ∧ α ≤ 1) ∧
    ∀ b, A.Adapted b → (0 : Coordinates) ∈ b.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
        ∃ ν σ : Measure ℝ, IsFiniteMeasure ν ∧ IsFiniteMeasure σ ∧
          StrongProduct μ U φ P c ν σ ∧ IntervalBounds ν (labels U) ∧
          IntervalBounds σ (labels U) ∧ L ν σ (labels U)

variable [BorelSpace M] [IsFiniteMeasure μ]

/-- Restriction of a family of products.
Keep the same coordinate measures when restricting the flow measure to a disk. -/
theorem LocalProducts.restrict {L : Measure ℝ → Measure ℝ → Set ℝ → Prop}
    (h : LocalProducts A μ φ P L) (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (b : Chart M) (hb : A.Adapted b) (hz : (0 : Coordinates) ∈ b.target) :
    ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
      ∃ D : PlaqueProduct μ U, L D.first D.second (labels U) := by
  obtain ⟨c,α,K,hc,hφ,hα,g⟩ := h
  obtain ⟨r,hr,k⟩ := g b hb hz
  obtain ⟨d,hd,f⟩ := restrict_product hb hz
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro U hu hs
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨ν,σ,hν,hσ,hg,hx,hy,hL⟩ := k U hu h₁
  obtain ⟨m,hm,hi⟩ := in_box U.adapted hp
  obtain ⟨β,a,C,R,H,he⟩ := f U hu h₂ μ m ν σ φ P c α K hi hg hc hφ hα
  refine ⟨⟨m,ν,σ,hm,hν,hσ,hi,hx,hy,?_⟩,hL⟩
  exact ⟨φ,α,K,P,c,β,a,C,4,R,_,_,_,_,hφ,hα,hc,H,he⟩

/-- Measured local data for the directional estimates.
Apply the geometric comparison to the first factor in forward time
and the second factor in reverse time. -/
theorem measured_atlas {μ₁ μ₂ : Measure M} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {φ₁ φ₂ : M → ℝ}
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hp₁ : ∀ t, MeasurePreserving (A.act t) μ₁ μ₁)
    (hp₂ : ∀ t, MeasurePreserving (A.act t) μ₂ μ₂)
    (h : LocalProducts A μ φ P (fun _ _ _ => True))
    (h₁ : LocalProducts A μ₁ φ₁ 0 (fun ν _ => LengthBounds ν))
    (h₂ : LocalProducts A μ₂ φ₂ 0 (fun _ σ => LengthBounds σ)) :
    Scales.LocalData A μ μ₁ μ₂ := by
  refine local_data ?_ (h₁.restrict hp₁) (h₂.restrict hp₂)
  intro b hb hz
  obtain ⟨δ,hδ,g⟩ := h.restrict hp b hb hz
  exact ⟨δ,hδ,fun U hu hd => ⟨(g U hu hd).choose⟩⟩

end Flows.Anosov.Equilibrium
