module

public import Flows.Framework.Cancellation.DistinguishedAverage
public import Flows.Framework.Cancellation.AverageParameters

/-! # Uniform choices for the averaging estimate -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
open EndpointBounds
variable {G : Boxes.Data X Y} {b ρ : ℝ} {w : X → ℝ≥0∞}
    {σ : G.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z weights C α r G) (hZ : MeasurableSet Z)
    (h : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z weights G P.val C c γ b β r ρ (σ P))

/-- Order of the choices.
Choose the length first, then the dyadic scale ratio and
finally the tolerance for both pair comparisons. -/
theorem average_choices {ξ : ℝ} (he : 0 < η) (he' : η < 1)
    (hC : 0 ≤ C) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) (hξ : 0 < ξ) :
    ∃ N : ℕ, 0 < N ∧ ∃ a ξ₀ : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < ξ₀ ∧
      2*(N:ℝ)^(η-1) ≤ ξ/4 ∧
      N*Real.sqrt (K/c)*(4 + 8*(2/(c*a)))*ξ₀ ≤ ξ/4 ∧
      N*Real.sqrt (K/c)*40*Real.sqrt L * min 1 ((C*(C*a))^η) ≤ ξ/4 := by
  obtain ⟨N,hN,h₁⟩ := average_length he' (show 0 < ξ/4 by positivity)
  let B := N*Real.sqrt (K/c)*40*Real.sqrt L
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨a,ha,ha',h₃⟩ := average_scale he hC (show 0 < ξ/4/B by positivity)
  let A := N*Real.sqrt (K/c)*(4 + 8*(2/(c*a)))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨N,hN,a,ξ/4/A,ha,ha',by positivity,h₁,?_,?_⟩
  · exact (mul_div_cancel₀ (ξ/4) hA.ne').le
  rw [mul_comm]
  exact (le_div_iff₀ hB).mp h₃

end
end Flows.Framework.YoungStructure.Realization
