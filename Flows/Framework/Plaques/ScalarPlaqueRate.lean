module

public import Flows.Framework.Plaques.ScalarObservation

/-! # Exponential equidistribution of complex profiles -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {Z : Set X} {C c γ D β α₀ α R : ℝ}

/-- For Proposition 10.1. Complex plaque decay.
One rate works for every past and every real observation time. -/
theorem plaque_decay_complex (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α₀)
    (ht : T.ExponentialTail) (ha : 0 < α) (ha' : α ≤ 1) (hr : 1 ≤ R) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      ∀ (u : ComplexProfile X Y) (K : ℝ), u.Regular K α R →
        ∀ L (g : M → ℂ), HolderControl g 1 L → ∀ t : ℝ,
          ‖u.observe ψ T.u T.ν t g - u.mass T.ν * (∫ p, g p ∂V.phaseMeasure)‖ ≤
            P * K * L * Real.exp (-d*t) := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure V.phaseMeasure := ⟨V.phase_invariant.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨P,d,hP,hd,h⟩ := V.plaque_decay H hD ht ha ha' hr
  refine ⟨4*P,d,by positivity,hd,?_⟩
  intro u K hu L g hg t
  have hi := hg.integrable (μ := V.phaseMeasure) one_pos
  obtain ⟨hr',hi'⟩ := u.observe_parts ψ T.unstable_origin T.mass t
    (hg.continuous one_pos).measurable hg.bound
  have h₁ : u.re.Regular K α R := hu.part Complex.reCLM Complex.abs_re_le_norm
  have h₂ : u.im.Regular K α R := hu.part Complex.imCLM Complex.abs_im_le_norm
  obtain ⟨h₃,h₄⟩ := hg.components
  obtain ⟨ha₁,ha₂⟩ := u.mass_parts T.mass
  refine (bilinear_bound (K := P*K*L*Real.exp (-d*t)) hr' hi' ?_ ?_ ?_ ?_).trans_eq (by ring)
  · rw [ha₁,(integral_parts hi).1]
    exact h _ _ h₁ _ _ h₃ t
  · rw [ha₂,(integral_parts hi).2]
    exact h _ _ h₂ _ _ h₄ t
  · rw [ha₁,(integral_parts hi).2]
    exact h _ _ h₁ _ _ h₄ t
  · rw [ha₂,(integral_parts hi).1]
    exact h _ _ h₂ _ _ h₃ t

end
end Flows.Framework.YoungStructure.Realization
