module

public import Flows.Anosov.Pressure.PlaqueCenterFormula
public import Flows.Anosov.Equilibrium.AppendixRealize

/-! # Equilibrium measures and their plaque formulas -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Equilibrium and pressure for the common pair.
The normalization computed from separated sums is variational pressure.
Every equilibrium measure has the lifted product formula. -/
theorem product_equilibrium (H : ProductFamilies A φ P)
    (hf : HolderControl φ α K) (hα : α ∈ Ioc (0:ℝ) 1) :
    A.pressure φ = (P : EReal) ∧ (∃! μ : Measure M, A.Equilibrium φ μ) ∧
      ∀ μ : Measure M, A.Equilibrium φ μ → LiftFormula μ H.F H.G := by
  obtain ⟨ν,hn,h⟩ := H.realize
  obtain ⟨he,hp,hu⟩ := h.unique H.forward H.reverse hn hf hα
  refine ⟨hp,⟨ν,he,hu⟩,?_⟩
  intro μ hm
  rwa [hu μ hm]

/-- For Lemma A.3. Conformal measures at variational pressure.
All sufficiently small radii work with the same real exponent.
Both families use the original potential, with time reversed on the stable lines. -/
theorem conformal_measures (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t))
    (hf : HolderControl φ α K) (hα : α ∈ Ioc (0:ℝ) 1) :
    ∃ P : ℝ, A.pressure φ = (P : EReal) ∧ (∃! μ : Measure M, A.Equilibrium φ μ) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ H : ProductFamilies A φ P,
        H.F.a = a ∧ H.F.r = r ∧ H.G.r = r ∧ ConformalArcs H.F ∧ ConformalArcs H.G ∧
        ∀ μ : Measure M, A.Equilibrium φ μ → LiftFormula μ H.F H.G := by
  have h := product_families ht ha hu hs hf hα.1
  obtain ⟨_,P,H,_⟩ := h.exists
  obtain ⟨hp,he,_⟩ := product_equilibrium H hf hα
  refine ⟨P,hp,he,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨Q,F,h₁,h₂,h₃,_⟩ := hr
  obtain ⟨hq,_,hl⟩ := product_equilibrium F hf hα
  have heq : Q = P := EReal.coe_injective (hq.symm.trans hp)
  subst Q
  exact ⟨F,h₁,h₂,h₃,F.conformal_arcs.1,F.conformal_arcs.2,hl⟩

/-- The three plaque identities.
The two auxiliary measures come from the geometric potentials.
The equilibrium measure for the prescribed potential is unchanged. -/
theorem three_plaques (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t))
    (he : A.Equilibrium φ μ) :
    ∃ (P : ℝ) (ν σ : Measure M), A.pressure φ = (P : EReal) ∧
      A.Invariant ν ∧ A.Invariant σ ∧ PlaqueFormula A μ φ P ∧
      PlaqueFormula A ν (potential A) 0 ∧ PlaqueFormula A σ (potential A.backward) 0 := by
  obtain ⟨α,K,hα,hα',hf⟩ := he.1
  obtain ⟨P,hp,_,h⟩ := conformal_measures ht ha hu hs hf ⟨hα,hα'⟩
  obtain ⟨_,H,_,_,_,_,_,hl⟩ := h.exists
  obtain ⟨_,U,S,_⟩ := (geometric_products ht ha hu hs).exists
  obtain ⟨ν,hn,h₁⟩ := U.realize
  obtain ⟨σ,hσ,h₂⟩ := S.realize
  exact ⟨P,ν,σ,hp,hn,hσ,(hl μ he).plaques H.forward H.reverse,
    h₁.plaques U.forward U.reverse,h₂.plaques S.forward S.reverse⟩

end Flows.Anosov.Equilibrium
