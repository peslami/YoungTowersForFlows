module

public import Flows.Anosov.Geometry.Generated
public import Flows.Anosov.Equilibrium.TransitiveEquilibrium
public import Flows.Anosov.Plante.PlanteCriterionFinal
public import Flows.Anosov.Characterization.MixingSmooth

/-! # Exponential mixing and the circuit criterion for Anosov flows -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]

/-- For Theorem B. Converse from one equilibrium measure.
Transitivity supplies full support, so real observables suffice. -/
theorem Flow.Transitive.top_of_mixing {A : Flow M} (ht : A.Transitive)
    {φ : M → ℝ} {μ : Measure M} (he : A.Equilibrium φ μ)
    (hm : A.ExponentialMixing μ ℝ) : A.TopMixing := by
  let _ := (ht.support he).1
  exact Flow.top_of_equilibrium he hm

/-- Theorem B (Exponential mixing on a transitive three-manifold).
The C³ condition is imposed on the generator. Each Hölder potential has
a unique equilibrium measure. The four equivalent conditions are topological
mixing, failure of joint integrability, a nonclosing circuit of strong lifts
and exponential mixing for all equilibrium measures. -/
theorem Generated.theoremB (g : Generated M) (ht : g.flow.Transitive) :
    (∀ (φ : M → ℝ) (α K : ℝ), α ∈ Ioc (0:ℝ) 1 → HolderControl φ α K →
      ∃! μ : Measure M, g.flow.Equilibrium φ μ) ∧
    (g.flow.TopMixing ↔ ¬ g.flow.JointlyIntegrable) ∧
    (¬ g.flow.JointlyIntegrable ↔ g.flow.SmallCircuit) ∧
    (g.flow.SmallCircuit ↔ ∀ (φ : M → ℝ) (μ : Measure M), g.flow.Equilibrium φ μ →
      g.flow.ExponentialMixing μ ℝ ∧ g.flow.ExponentialMixing μ ℂ) := by
  obtain ⟨hi,hj⟩ := Flow.plante ht
  refine ⟨?_,hi,hj,?_⟩
  · intro φ α K ha hf
    obtain ⟨_,μ,_,he,hu,_⟩ := ht.equilibrium hf ha
    exact ⟨μ,he,hu⟩
  constructor
  · intro hc φ μ he
    exact (hi.mpr (hj.mpr hc)).exponential he
  intro h
  have hf : HolderControl (fun _ : M => (0:ℝ)) 1 0 := by
    exact ⟨le_rfl,by simp,by simp⟩
  obtain ⟨_,μ,_,he,_⟩ := ht.equilibrium hf ⟨one_pos,le_rfl⟩
  exact (ht.top_of_mixing he (h _ μ he).1).circuit

end Flows.Anosov
