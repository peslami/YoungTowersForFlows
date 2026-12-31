module

public import Flows.Anosov.Pressure.PlaqueOrder
public import Flows.Anosov.Scales.ScalesMeanDirection
public import Flows.Anosov.Pressure.PlaqueBridgeLocal
public import Flows.Anosov.Pressure.PlaqueTransitiveLocal

/-! # Conformal families with a common exponent in both time directions -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open Equilibrium
open scoped Topology

/-- One forward family at every sufficiently small radius. -/
theorem small_families (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hf : HolderControl φ α K) (hα : 0 < α) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ P : ℝ,
      Normalized {D : LeafDistance A ℝ a | D.UnitLine} φ P r ∧
      ∃ F : PlaqueFamily A φ P, F.a = a ∧ F.r = r ∧
        F.C = {D : LeafDistance A ℝ F.a | D.UnitLine} := by
  obtain ⟨δ,hδ,h⟩ := local_sums_transitive ht ha (fun _ hD => hD) (translated_lines hu) hf hα
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  obtain ⟨t,c,ht',he,hc,hl⟩ := h r hr
  exact family_of_local ha hu hf hα hr.1 ht' he hc hl

/-- Common exponential normalization.
Compare the two rates in both directions before forming the product.
The common value is identified with variational pressure after gluing. -/
theorem paired_families (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t))
    (hf : HolderControl φ α K) (hα : 0 < α) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ P : ℝ,
      Normalized {D : LeafDistance A ℝ a | D.UnitLine} φ P r ∧
      Normalized {G : LeafDistance A.backward ℝ a | G.UnitLine} φ P r ∧
      ∃ (F : PlaqueFamily A φ P) (G : PlaqueFamily A.backward φ P),
        F.a = a ∧ G.a = a ∧ F.r = r ∧ G.r = r ∧
        F.C = {D : LeafDistance A ℝ F.a | D.UnitLine} ∧
        G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine} := by
  obtain ⟨δ,hδ,h⟩ := order_rates ht ha hu hs hf hα
  have hu' : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.backward.un (-t) p ≤ exp (-a*t) := by
    rwa [Scales.twice_backward]
  have h' := order_rates ht.backward ha hs hu' hf hα
  rw [Scales.twice_backward] at h'
  obtain ⟨η,hη,g⟩ := h'
  filter_upwards [Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT hη,small_families ht ha hu hf hα,
    small_families ht.backward ha hs hf hα] with r hr hr' hf' hg'
  obtain ⟨P,hP,F,hF⟩ := hf'
  obtain ⟨Q,hQ,G,hG⟩ := hg'
  have he := le_antisymm (h r hr P Q hP hQ) (g r hr' Q P hQ hP)
  subst Q
  exact ⟨P,hP,hQ,F,G,hF.1,hG.1,hF.2.1,hG.2.1,hF.2.2,hG.2.2⟩


end Flows.Anosov.Flow.LeafDistance
