module

public import Flows.Anosov.Equilibrium.AppendixPlaqueFamily
public import Flows.Anosov.Equilibrium.EquilibriumPotentialHolder

/-! # The three plaque families in the directional estimate -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits Flow Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ μ₁ μ₂ : Measure M}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {φ : M → ℝ} {P α K : ℝ}

/-- Local data from strong arc projections.
For the two geometric potentials use their respective unstable directions
and the zero pressure in the plaque formulas. -/
theorem PlaqueFormula.localData (h : PlaqueFormula A μ φ P)
    (h₁ : PlaqueFormula A μ₁ (potential A) 0)
    (h₂ : PlaqueFormula A μ₂ (potential A.backward) 0)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hp₁ : ∀ t, MeasurePreserving (A.act t) μ₁ μ₁)
    (hp₂ : ∀ t, MeasurePreserving (A.act t) μ₂ μ₂)
    (hφ : HolderControl φ α K) (hα : 0 < α ∧ α ≤ 1) :
    Scales.LocalData A μ μ₁ μ₂ := by
  obtain ⟨_,_,ha,hg⟩ := potential_holder A
  obtain ⟨_,_,hb,hf⟩ := potential_holder A.backward
  exact measured_atlas hp hp₁ hp₂
    (h.localProducts hφ hα (fun _ _ _ _ _ => trivial))
    (h₁.localProducts hg ha (fun _ _ _ g _ => g rfl rfl))
    (h₂.localProducts hf hb (fun _ _ _ _ f => f rfl rfl))

end Flows.Anosov.Equilibrium
