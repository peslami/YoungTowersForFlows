module

public import Flows.Anosov.Equilibrium.GibbsUniqueLift
public import Flows.Anosov.Equilibrium.AppendixCenterProduct

/-! # Identification from the weak stable center formula -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable [MeasurableSpace M] {μ : Measure M} {c : ℝ}

/-- Lifting the weak stable center formula.
Choose arclength parametrizations after fixing the two strong arcs.
The change of coordinates keeps the same normalizing constant. -/
theorem lift_of_center (F : PlaqueFamily A φ P) (G : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-G.a*t))
    (hc : 0 < c)
    (h : ∀ W, A.Adapted W → (0 : Coordinates) ∈ W.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = W → 2*U.r < δ → CenterProduct μ U F G c) :
    LiftFormula μ F G := by
  refine ⟨c,hc,?_⟩
  intro W hw hz
  obtain ⟨δ,hd,g⟩ := h W hw hz
  refine ⟨δ,hd,?_⟩
  intro U hu' hr
  obtain ⟨D,E,p,q,hD,hE,hp,hq,he,hk,⟨_,_,hl⟩,⟨_,_,hm⟩⟩ := center_measures U hu hb
  exact ⟨D,E,p,q,hD,hE,hp,hq,he,hk,(center_product_iff μ F G hf hg hφ hα hu hs hb
    ⟨D,p,hD,hp,hl.inj,he⟩ ⟨E,q,hE,hq,hm.inj,hk⟩ hc).mp (g U hu' hr)⟩

/-- Uniqueness from the weak stable center formula.
One common constant suffices for all sufficiently small boxes. -/
theorem unique_of_center [BorelSpace M] (F : PlaqueFamily A φ P) (G : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine})
    (hm : A.Invariant μ) (hφ : HolderControl φ α K) (hα : α ∈ Ioc (0:ℝ) 1)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-G.a*t))
    (hc : 0 < c)
    (h : ∀ W, A.Adapted W → (0 : Coordinates) ∈ W.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = W → 2*U.r < δ → CenterProduct μ U F G c) :
    A.Equilibrium φ μ ∧ A.pressure φ = (P : EReal) ∧
      ∀ ν : Measure M, A.Equilibrium φ ν → ν = μ :=
  (lift_of_center F G hf hg hφ hα.1 hu hs hb hc h).unique hf hg hm hφ hα

end Flows.Anosov.Equilibrium
