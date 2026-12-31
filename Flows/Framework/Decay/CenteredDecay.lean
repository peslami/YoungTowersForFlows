module

public import Flows.Framework.Mixing.Main

/-! # Uniform replacement and centered observations -/

@[expose] public section
open MeasureTheory Set
namespace Flows.Framework.YoungStructure.Realization
universe v
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {Z : Set X} {C c γ D β α : ℝ} (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (ht : T.ExponentialTail)
include hD ht


/-- Lemma 9.2 (One step at both index ranges).
Choose the replacement and recovery constants before
choosing the initial scale or the target scale. -/
theorem uniform_step {w : Profile X Y} {η : ℝ} (hw : w.Reference)
    (he : 0 < η) (he' : η < T.ζ/2) : w.UniformStep ψ T.u T.ν η := by
  have hz : η ≤ T.ζ := by linarith
  obtain ⟨a,A,b,ha,hA,hb,hr⟩ := V.replacement_of_cases hw (V.short_input H hD ht hw he hz)
    (V.delayed_input ht (V.no_eigen H hD).2.1 hw he hz)
  exact (V.recovery_of_stable ht ha hA hb he).step hw he he' hr

/-- Theorem 9.1 (Decay of centered observations).
For each reference a single dyadic scale works for every
sufficiently small positive index exponent. -/
theorem decay_centered {w : Profile X Y} {η : ℝ} (hw : w.Reference)
    (he : 0 < η) (he' : η < T.ζ/2) :
    ∃ ε Q : ℝ, 0 < ε ∧ AdmissibleScale Q ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ε →
      ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ j : ℕ, ∀ u : Profile X Y, u.Amplitude η 1 →
        ∀ L g, HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t →
          |u.centered w ψ T.u T.ν Q j t g| ≤ A*2^(ξ*j)*Real.exp (-d*t)*L := by
  let _ := T.phase_borel
  obtain ⟨ε,Q,hε,hQ,h⟩ := (V.uniform_step H hD ht hw he he').decay T.unstable_origin T.mass
  refine ⟨ε,Q,hε,hQ,?_⟩
  intro ξ hξ hξ'
  obtain ⟨A,d,hA⟩ := h ξ hξ hξ'
  exact ⟨2*A,d,mul_pos zero_lt_two hA.constant,hA.rate,
    fun j _ hu _ _ hg _ ht' => hA.lipschitz j hu hg ht'⟩

end Flows.Framework.YoungStructure.Realization
