module

public import Flows.Framework.Replacement.DelayedBounds

/-! # Exponential mixing and equidistribution -/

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

/-- Choice of the reference.
The past marginal has unit mass, so a reference can be
chosen independently of all test exponents. -/
theorem centered : T.CenteredDecay := by
  obtain ⟨y,_⟩ := nonempty_of_measure_ne_zero (show V.E.m.snd univ ≠ 0 by simp [V.E.mass])
  obtain ⟨w,_,hw⟩ := Profile.exists_reference (X := X) (V.π y)
  exact V.centered_decay H hD ht hw

/-- Proposition 10.1 (Real plaque decay).
The constants are uniform over the past and all profiles
with the given exponent and support radius. -/
theorem plaque_decay {a R : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hr : 1 ≤ R) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure a R P d :=
  V.decay_of_centered ht (V.centered H hD ht) ha ha' hr

/-- Theorem 3.5 (Young structures with exponential tails).
Approximate landing characterizes exponential equidistribution.
Mixing holds for real and complex observables. The last estimate
holds at every individual unstable plaque. -/
theorem main :
    (∀ σ : SignedMeasure M, Lands.{v} T σ ↔ Equidistributes ψ V.phaseMeasure σ) ∧
    (∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
        CorrelationRate ψ V.phaseMeasure ℝ a b P d ∧
        CorrelationRate ψ V.phaseMeasure ℂ a b (4*P) d) ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      ∀ (y : Y) (F : X → ℝ) (N : ℝ), 0 ≤ N → (∀ x, |F x| ≤ N) →
        (∀ x z, |F x - F z| ≤ N * dist x z ^ a) →
        ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
          |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
            (∫ x, F x ∂T.ν) * (∫ p, g p ∂V.phaseMeasure)| ≤ P * L * Real.exp (-d*t) * N) := by
  have hc := V.centered H hD ht
  exact ⟨fun _ => V.landing_of_centered ht hc,fun _ _ => V.mixing_of_centered ht hc,
    fun _ => V.single_plaque_of_centered ht hc⟩

end Flows.Framework.YoungStructure.Realization
