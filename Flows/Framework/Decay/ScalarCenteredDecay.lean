module

public import Flows.Framework.Decay.ScalarCentered

/-! # Centered decay for complex amplitudes and Lipschitz tests -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {Z : Set X} {C c γ D β α : ℝ}

/-- For Theorem 9.1. Decay of complex centered observations.
The scale is common to all sufficiently small positive index exponents. -/
theorem decay_centered_complex (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (ht : T.ExponentialTail) {w : Profile X Y} {η : ℝ} (hw : w.Reference)
    (he : 0 < η) (he' : η < T.ζ/2) :
    ∃ ε Q : ℝ, 0 < ε ∧ AdmissibleScale Q ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ε →
      ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ j : ℕ, ∀ u : ComplexProfile X Y, u.Amplitude η 1 →
        ∀ L (g : M → ℂ), HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t →
          ‖u.centered w ψ T.u T.ν Q j t g‖ ≤ A*2^(ξ*j)*Real.exp (-d*t)*L := by
  obtain ⟨ε,Q,hε,hQ,h⟩ := V.decay_centered H hD ht hw he he'
  refine ⟨ε,Q,hε,hQ,fun ξ hξ hξ' => ?_⟩
  obtain ⟨A,d,hA,hd,hb⟩ := h ξ hξ hξ'
  refine ⟨4*A,d,by positivity,hd,fun j u hu L g hg t ht' => ?_⟩
  rw [mul_assoc (4:ℝ) A,mul_assoc (4:ℝ),mul_assoc (4:ℝ)]
  exact ComplexProfile.centered_bound hu (fun v hv => hb j v hv L _ hg.components.1 t ht')
    (fun v hv => hb j v hv L _ hg.components.2 t ht')

end Flows.Framework.YoungStructure.Realization
