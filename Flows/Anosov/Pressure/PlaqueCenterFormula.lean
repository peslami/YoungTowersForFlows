module

public import Flows.Anosov.Conformal.PlaqueGeometricProducts
public import Flows.Anosov.Equilibrium.GibbsUniqueCenter

/-! # Recovering the iterated integral from the lifted identity -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}

open Transverse
variable [MeasurableSpace M] {μ : Measure M}

/-- Integral over the weak stable center plaque.
One normalization works simultaneously for all charts and all choices
of continuous arclength lifts in the iterated integral. -/
theorem ProductFamilies.center_formula (H : ProductFamilies A φ P)
    (h : LiftFormula μ H.F H.G) :
    ∃ c > 0, ∀ b, A.Adapted b → (0 : Coordinates) ∈ b.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ → CenterProduct μ U H.F H.G c := by
  obtain ⟨c,hc,k⟩ := h
  obtain ⟨_,_,ha,hf⟩ := H.regular
  refine ⟨c,hc,?_⟩
  intro b hb hz
  obtain ⟨δ,hd,g⟩ := k b hb hz
  refine ⟨δ,hd,?_⟩
  intro U hu hr
  obtain ⟨D,E,p,q,hD,hE,hp,hq,h₁,h₂,hm⟩ := g U hu hr
  obtain ⟨_,_,hl⟩ := hD.first_chart hp h₁
  obtain ⟨_,_,hn⟩ := second_chart hE hq h₂
  exact (center_product_iff μ H.F H.G H.forward H.reverse hf ha H.unstable H.stable H.backward
    ⟨D,p,hD,hp,hl.inj,h₁⟩ ⟨E,q,hE,hq,hn.inj,h₂⟩ hc).mpr hm

end Flows.Anosov.Equilibrium
