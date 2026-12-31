module

public import Flows.Anosov.Pressure.PlaquePaired
public import Flows.Anosov.Equilibrium.AppendixProductFamilies

/-! # Construction of both families used in the local product -/

@[expose] public section
open Set Filter Real Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a : ℝ}

/-- Existence of both families.
The radius is arbitrary below a common threshold. The normalized sums
on either family use the same exponent and expansion scale. -/
theorem product_families (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t))
    (hf : HolderControl φ α K) (hα : 0 < α) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ (P : ℝ) (H : ProductFamilies A φ P),
      H.F.a = a ∧ H.F.r = r ∧ H.G.r = r ∧
      Normalized {D : LeafDistance A ℝ a | D.UnitLine} φ P r ∧
      Normalized {D : LeafDistance A.backward ℝ a | D.UnitLine} φ P r := by
  filter_upwards [paired_families ht ha hu hs hf hα] with r h
  obtain ⟨P,hp,hq,F,G,hF,hG,hr,hr',hu',hs'⟩ := h
  exact ⟨P,⟨F,G,hu',hs',hG.trans hF.symm,by rwa [hF],by rwa [hF],⟨α,K,hα,hf⟩⟩,
    hF,hr,hr',hp,hq⟩

end Flows.Anosov.Equilibrium
