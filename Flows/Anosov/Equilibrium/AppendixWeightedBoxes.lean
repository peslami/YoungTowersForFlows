module

public import Flows.Anosov.Equilibrium.AppendixReversedWeight

/-! # Choosing the two widths for the directional estimate -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits Flow Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} {P : ℝ} {L : Measure ℝ → Measure ℝ → Set ℝ → Prop}

/-- Width for a normalized product.
Choose the width before the box within each adapted chart. -/
theorem LocalProducts.weighted (h : LocalProducts A μ φ P L)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) :
    ∃ ρ : Chart M → ℝ, (∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) ∧
      ∀ U : Passage.Box A, 2*U.r < ρ U.b →
        ∃ (B : MeasuredBox μ U) (β : ℝ), 0 < β ∧ Weight (labels U ×ˢ labels U) β B.H := by
  classical
  have hall (b : Chart M) : ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ →
      ∃ D : PlaqueProduct μ U, L D.first D.second (labels U) := by
    by_cases hb : A.Adapted b ∧ (0 : Coordinates) ∈ b.target
    · exact h.restrict hp b hb.1 hb.2
    refine ⟨1,one_pos,?_⟩
    intro U hu _
    subst b
    exact (hb ⟨U.adapted,U.outer (Metric.mem_closedBall_self (by linarith [U.pos]))⟩).elim
  choose ρ hρ g using hall
  refine ⟨ρ,fun b _ _ => hρ b,?_⟩
  intro U hu
  obtain ⟨D,_⟩ := g U.b U rfl hu
  obtain ⟨B,β,hβ,_,_,_,_,_,hw,_⟩ := D.normalize
  exact ⟨B,β,hβ.1,hw⟩

/-- Weighted boxes in both directions.
A single forward product formula suffices after reflecting the chart height. -/
theorem LocalProducts.weighted_boxes (h : LocalProducts A μ φ P L)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) :
    ∃ ρ ρ' : Chart M → ℝ,
      (∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) ∧
      (∀ b, A.backward.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ' b) ∧
      (∀ U : Passage.Box A, 2*U.r < ρ U.b →
        ∃ (B : MeasuredBox μ U) (β : ℝ), 0 < β ∧ Weight (labels U ×ˢ labels U) β B.H) ∧
      (∀ U : Passage.Box A.backward, 2*U.r < ρ' U.b →
        ∃ (B : MeasuredBox μ U) (β : ℝ), 0 < β ∧ Weight (labels U ×ˢ labels U) β B.H) := by
  obtain ⟨ρ,hρ,g⟩ := h.weighted hp
  refine ⟨ρ,fun b => ρ (reverseBox b),hρ,?_,g,?_⟩
  · intro b hb hz
    have he := reverse_adapted hb
    rw [twice_backward] at he
    exact hρ _ he ⟨mem_univ _,by change reverseLabels.symm 0 ∈ b.target; rwa [map_zero]⟩
  have g' : ∀ U : Passage.Box A.backward.backward, 2*U.r < ρ U.b →
      ∃ (B : MeasuredBox μ U) (β : ℝ), 0 < β ∧ Weight (labels U ×ˢ labels U) β B.H := by
    rwa [twice_backward]
  intro U hu
  obtain ⟨B,β,hβ,hw⟩ := g' (exchange U) hu
  obtain ⟨C,hC⟩ := weight_restore B hβ hw
  exact ⟨C,β,hβ,hC⟩

end Flows.Anosov.Equilibrium
