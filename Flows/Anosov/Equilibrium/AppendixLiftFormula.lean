module

public import Flows.Anosov.Equilibrium.AppendixDiscreteFamily
public import Flows.Anosov.Equilibrium.AppendixPlaqueData

/-! # From strong arcs lifted to arclength lines to the product estimates -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow LeafDistance Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P : ℝ} [MeasurableSpace M] {μ : Measure M}

/-- Product identity in lifted arclength coordinates.
The two strong center arcs lift continuously to complete unit speed lines.
Pull the two conformal measures back to the chart labels in the identity. -/
def LiftFormula (μ : Measure M) (F : PlaqueFamily A φ P)
    (G : PlaqueFamily A.backward φ P) :=
  ∃ c > 0, ∀ b, A.Adapted b → (0 : Coordinates) ∈ b.target →
    ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
      ∃ (D : LeafDistance A ℝ F.a) (E : LeafDistance A.backward ℝ G.a) (p q : ℝ → ℝ),
        D.UnitLine ∧ E.UnitLine ∧ ContinuousOn p (labels U) ∧ ContinuousOn q (labels U) ∧
        (∀ x ∈ labels U, D.point (p x) = (outer_origin U).oU x 0) ∧
        (∀ y ∈ labels U, E.point (q y) = (outer_origin U).oU 0 y) ∧
        StrongProduct μ U φ P c
          (projected p (labels U) (D.leafMeasure F.ha φ P F.r))
          (projected q (labels U) (E.leafMeasure G.ha φ P G.r))

/-- The lifted identity gives the plaque formula.
Prove the label bounds separately for the two time directions. -/
theorem LiftFormula.plaques {F : PlaqueFamily A φ P} {G : PlaqueFamily A.backward φ P}
    (h : LiftFormula μ F G)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {E : LeafDistance A.backward ℝ G.a | E.UnitLine}) :
    PlaqueFormula A μ φ P := by
  obtain ⟨c,hc,k⟩ := h
  refine ⟨F,G,c,hc,?_⟩
  intro b hb hz
  obtain ⟨δ,hd,g⟩ := k b hb hz
  refine ⟨δ,hd,?_⟩
  intro U hu hr
  obtain ⟨D,E,p,q,hD,hE,hp,hq,h₁,h₂,hm⟩ := g U hu hr
  obtain ⟨l,L,hl⟩ := hD.first_chart hp h₁
  obtain ⟨m,N,hn⟩ := second_chart hE hq h₂
  exact ⟨_,_,⟨D,by rw [hf]; exact hD,p,l,L,hl,h₁,rfl⟩,
    ⟨E,by rw [hg]; exact hE,q,m,N,hn,h₂,rfl⟩,hm⟩

end Flows.Anosov.Equilibrium
