module

public import Flows.Anosov.Pressure.PlaqueZeroPaired
public import Flows.Anosov.Conformal.PlaqueConformalArcs

/-! # Two geometric potentials in the original time direction -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}

/-- For Lemma 13.6 and Lemma A.5. Both geometric families in forward time.
Use the growth rate on the reversed leaves to determine the exponent
for the reversed geometric potential. Keep the original direction of
the product charts in both cases. -/
theorem geometric_products (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ (U : ProductFamilies A (potential A) 0)
        (S : ProductFamilies A (potential A.backward) 0),
        U.F.a = a ∧ S.F.a = a ∧ U.F.r = r ∧ U.G.r = r ∧ S.F.r = r ∧ S.G.r = r := by
  obtain ⟨_,_,h₁,hf⟩ := potential_holder A
  obtain ⟨_,_,h₂,hg⟩ := potential_holder A.backward
  filter_upwards [self_mem_nhdsWithin,paired_geometric ht ha hu hs,
    product_families ht ha hu hs hg h₂.1] with r hr h k
  obtain ⟨_,_,F,G,hF,hG,hr₁,hr₂,hc,hd⟩ := h
  obtain ⟨Q,S,he,hr₃,hr₄,_,hQ⟩ := k
  have hz := hQ.geometric_zero ha hs hr
  subst Q
  exact ⟨⟨F,G,hc,hd,hG.trans hF.symm,by rwa [hF],by rwa [hF],⟨_,_,h₁.1,hf⟩⟩,
    S,hF,he,hr₁,hr₂,hr₃,hr₄⟩

end Flows.Anosov.Equilibrium
