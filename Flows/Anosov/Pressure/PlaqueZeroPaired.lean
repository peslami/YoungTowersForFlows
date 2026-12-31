module

public import Flows.Anosov.Pressure.PlaqueZero
public import Flows.Anosov.Pressure.PlaquePaired

/-! # The two conformal families for the unstable geometric potential -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
open Normal Equilibrium

/-- Paired geometric families at zero.
Use the unstable geometric potential of the forward flow on both
families. The forward length comparison determines their common exponent. -/
theorem paired_geometric (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Normalized {D : LeafDistance A ℝ a | D.UnitLine} (potential A) 0 r ∧
      Normalized {G : LeafDistance A.backward ℝ a | G.UnitLine} (potential A) 0 r ∧
      ∃ (F : PlaqueFamily A (potential A) 0) (G : PlaqueFamily A.backward (potential A) 0),
        F.a = a ∧ G.a = a ∧ F.r = r ∧ G.r = r ∧
        F.C = {D : LeafDistance A ℝ F.a | D.UnitLine} ∧
        G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine} := by
  obtain ⟨α,K,hα,hf⟩ := potential_holder A
  filter_upwards [self_mem_nhdsWithin,paired_families ht ha hu hs hf hα.1] with r hr h
  obtain ⟨P,hP,hP',h⟩ := h
  have he := hP.geometric_zero ha hu hr
  subst P
  exact ⟨hP,hP',h⟩

end Flows.Anosov.Flow.LeafDistance
