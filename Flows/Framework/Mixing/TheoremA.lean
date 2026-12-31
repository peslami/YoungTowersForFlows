module

public import Flows.Framework.Mixing.Main

/-! # Theorem A and uniform dependence on the landing data -/

@[expose] public section
open MeasureTheory Set
namespace Flows.Framework.YoungStructure.Realization
universe v u
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {Z : Set X} {C c γ D β α : ℝ} (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (ht : T.ExponentialTail)
include hD ht

/-- Theorem 3.5(i) (Uniformity). Fix the six landing constants.
A single exponent works for every variation bound. -/
theorem uniform_landing (K A a b η R : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ W : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ σ : SignedMeasure M,
      LandsWith.{u} T σ K A a b η R → σ.totalVariation.real univ ≤ W →
      ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
        |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂V.phaseMeasure)| ≤
          B * L * Real.exp (-s*t) := by
  by_cases he : ∃ σ, LandsWith.{u} T σ K A a b η R
  · obtain ⟨σ₀,h₀⟩ := he
    obtain ⟨P,d,_,hd,hp⟩ := V.plaque_decay H hD ht h₀.exponent.1 h₀.exponent.2 h₀.radius
    let q := min b d
    let s := min (LandingScale.slope K A q * a) (q/2)
    have h := h₀.uniform hp.flow V.phase_invariant.1 hd
    refine ⟨s,h.2.1,fun W => ⟨max (2*K + max P (2*(1+2*R))*K^2)
      (2*W*Real.exp (s*(2*K))), ?_, ?_⟩⟩
    · have hk := h₀.upper
      have hr := h₀.radius
      exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
    intro σ hl hw L g hg t ht'
    have hL := hg.constant
    apply ((hl.uniform hp.flow V.phase_invariant.1 hd).2.2 L g hg t ht').trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by norm_num)) (Real.exp_pos _).le))
      (by positivity)) (Real.exp_pos _).le
  exact ⟨1,one_pos,fun _ => ⟨1,one_pos,fun σ hl => (he ⟨σ,hl⟩).elim⟩⟩

/-- Theorem A (Young towers for flows), in the precise form of Theorem 3.5.

The forward implication permits any label universe. The converse
constructs labels in the alphabet universe. Fixing the landing data
fixes the rate before the variation bound and the signed measure.

The two Lipschitz conditions in `FlowTest` apply to landing and
to individual plaques. Mixing allows arbitrary bounded Hölder
observables. The sum of the supremum norm and the Hölder seminorm
is an admissible common bound in each estimate. -/
theorem theoremA :
    (∀ σ : SignedMeasure M, Lands.{u} T σ → Equidistributes ψ V.phaseMeasure σ) ∧
    (∀ σ : SignedMeasure M, Equidistributes ψ V.phaseMeasure σ → Lands.{v} T σ) ∧
    (∀ K A a b η R : ℝ,
      ∃ s : ℝ, 0 < s ∧ ∀ W : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ σ : SignedMeasure M,
        LandsWith.{u} T σ K A a b η R → σ.totalVariation.real univ ≤ W →
        ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
          |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂V.phaseMeasure)| ≤
            B * L * Real.exp (-s*t)) ∧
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
  obtain ⟨hiff,hrates⟩ := V.main H hD ht
  refine ⟨fun _ hl => hl.equidistributes V ?_,fun σ => (hiff σ).mpr,
    V.uniform_landing H hD ht,hrates⟩
  intro a R ha ha' hr
  obtain ⟨P,d,hP,hd,hp⟩ := V.plaque_decay H hD ht ha ha' hr
  exact ⟨P,d,hP,hd,hp.flow⟩

end Flows.Framework.YoungStructure.Realization
