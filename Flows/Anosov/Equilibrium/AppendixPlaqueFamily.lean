module

public import Flows.Anosov.Equilibrium.AppendixPlaqueProjection

/-! # The two projected families in a local product formula -/

@[expose] public section
open Set MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits Flow Normal LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}

/-- Conformal measures in arclength.
Use the same covering radius and the same two mass bounds throughout one family. -/
structure PlaqueFamily (A : Flow M) (φ : M → ℝ) (P : ℝ) where
  a : ℝ
  ha : 0 < a
  C : Set (LeafDistance A ℝ a)
  r : ℝ
  δ : ℝ
  τ : ℝ
  c : ℝ≥0∞
  B : ℝ≥0∞
  hr : 0 < r
  hτ : 0 < τ
  translated : Translated C
  arc : ∀ D ∈ C, D.ArcTranslation
  mass : MassBounds C ha φ P r δ τ c B

/-- Projected measure of a prescribed arc.
Identify the points in the arclength and adapted coordinates on the entire interval. -/
def PlaqueFamily.projects (F : PlaqueFamily A φ P) (I : Set ℝ) (f : ℝ → M) (ν : Measure ℝ) :=
  ∃ D ∈ F.C, ∃ (p : ℝ → ℝ) (l L : ℝ), LabelArc p I l L ∧
    (∀ x ∈ I, D.point (p x) = f x) ∧ ν = projected p I (D.leafMeasure F.ha φ P F.r)

/-- Estimates for each prescribed arc.
Apply the projection estimates to a member of the translated family. -/
theorem PlaqueFamily.bounds {F : PlaqueFamily A φ P} {I : Set ℝ} {f : ℝ → M}
    {ν : Measure ℝ} (h : F.projects I f ν) (hφ : HolderControl φ α K) (hα : 0 < α) :
    IsFiniteMeasure ν ∧ IntervalBounds ν I ∧
      (φ = potential A → P = 0 → LengthBounds ν I) := by
  obtain ⟨D,hD,p,l,L,hp,_,rfl⟩ := h
  exact F.mass.projection hφ hα F.hr F.translated F.hτ hD (F.arc D hD) hp

variable [MeasurableSpace M] {μ : Measure M}

/-- Strong plaque formula.
Use arclength on the unstable and stable arcs through the center with the same potential
and pressure in both directions. -/
def PlaqueFormula (A : Flow M) (μ : Measure M) (φ : M → ℝ) (P : ℝ) :=
  ∃ (F : PlaqueFamily A φ P) (G : PlaqueFamily A.backward φ P) (c : ℝ), 0 < c ∧
    ∀ b, A.Adapted b → (0 : Coordinates) ∈ b.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
        ∃ ν σ : Measure ℝ,
          F.projects (labels U) (fun x => (outer_origin U).oU x 0) ν ∧
          G.projects (labels U) (fun y => (outer_origin U).oU 0 y) σ ∧
          StrongProduct μ U φ P c ν σ

/-- Interval bounds in both directions.
In each geometric case retain the corresponding length comparison. -/
theorem PlaqueFormula.localProducts {L : Measure ℝ → Measure ℝ → Set ℝ → Prop}
    (h : PlaqueFormula A μ φ P) (hφ : HolderControl φ α K) (hα : 0 < α ∧ α ≤ 1)
    (hl : ∀ ν σ I, (φ = potential A → P = 0 → LengthBounds ν I) →
      (φ = potential A.backward → P = 0 → LengthBounds σ I) → L ν σ I) :
    LocalProducts A μ φ P L := by
  obtain ⟨F,G,c,hc,k⟩ := h
  refine ⟨c,α,K,hc,hφ,hα,?_⟩
  intro b hb hz
  obtain ⟨δ,hd,g⟩ := k b hb hz
  refine ⟨δ,hd,?_⟩
  intro U hu hr
  obtain ⟨ν,σ,hν,hσ,e⟩ := g U hu hr
  obtain ⟨f,i,l⟩ := PlaqueFamily.bounds hν hφ hα.1
  obtain ⟨f',i',l'⟩ := PlaqueFamily.bounds hσ hφ hα.1
  exact ⟨ν,σ,f,f',e,i,i',hl ν σ _ l l'⟩

end Flows.Anosov.Equilibrium
