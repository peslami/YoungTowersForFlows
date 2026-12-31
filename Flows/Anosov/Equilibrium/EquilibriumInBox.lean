module

public import Flows.Anosov.Equilibrium.AppendixWeakAmbient
public import Flows.Anosov.Pressure.PlaqueEquilibrium

/-! # The equilibrium measure in a box -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Lemma A.4 (The equilibrium measure in a box).
For each sufficiently small covering radius, a single constant works
in every sufficiently small box, on every crossing weak stable plaque.
The time and stable integrations in `WeakProduct` use the strong stable
measure at the specified time. The inner integral uses the unstable
measure through that point. -/
theorem equilibrium_in_box (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t))
    (he : A.Equilibrium φ μ) :
    ∃ P : ℝ, A.pressure φ = (P : EReal) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ H : ProductFamilies A φ P,
        H.F.a = a ∧ H.F.r = r ∧ H.G.r = r ∧ ConformalArcs H.F ∧ ConformalArcs H.G ∧
        ∃ c > 0, ∀ b, A.Adapted b → (0 : Coordinates) ∈ b.target →
          ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ → H.WeakProduct μ U c := by
  obtain ⟨_,_,hα,hα',hf⟩ := he.1
  obtain ⟨P,hP,_,h⟩ := conformal_measures ht ha hu hs hf ⟨hα,hα'⟩
  refine ⟨P,hP,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨H,h₁,h₂,h₃,hF,hG,k⟩ := hr
  exact ⟨H,h₁,h₂,h₃,hF,hG,H.weak_product (k μ he)⟩

end Flows.Anosov.Equilibrium
