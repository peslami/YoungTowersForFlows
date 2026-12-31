module

public import Flows.Framework.Landing.SignedTests

/-! # Approximate landing on unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}

/-- For Definition 3.4. Approximation at one scale. The label
space can vary with the scale. Its measure has mass one. The
same family approximates every admissible test at all late times. -/
structure LandingApprox (T : YoungStructure ψ X Y ι) (σ : SignedMeasure M)
    (C A a c α R δ : ℝ) where
  Label : Type v
  [space : MeasurableSpace Label]
  m : Measure Label
  mass : m univ = 1
  U : ProfileFamily Label X Y
  regular : ∀ b, (U.profile b).Regular (C * δ ^ (-A)) α R
  finite : Integrable (fun b => Real.exp (c * U.delay b)) m
  delay : (∫ b, Real.exp (c * U.delay b) ∂m) ≤ C * δ ^ (-A)
  estimate : ∀ L g, FlowTest ψ L g → ∀ t : ℝ, C * Real.log (1/δ) + C ≤ t →
    |signedTest σ (g ∘ ψ.act t) - ∫ b, U.delayed ψ T.u T.ν t g b ∂m| ≤ C * L * δ ^ a

attribute [instance] LandingApprox.space

/-- Definition 3.4 (Approximate landing). One choice of constants,
exponent and radius works at every scale up to one. -/
structure LandsWith (T : YoungStructure ψ X Y ι) (σ : SignedMeasure M)
    (C A a c α R : ℝ) : Prop where
  upper : 0 < C
  growth : 0 < A
  accuracy : 0 < a
  decay : 0 < c
  exponent : 0 < α ∧ α ≤ 1
  radius : 1 ≤ R
  approximations : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    Nonempty (LandingApprox.{v} T σ C A a c α R δ)

/-- For Definition 3.4. Existence of landing constants. The
universe of the label spaces is independent of the phase space. -/
def Lands (T : YoungStructure ψ X Y ι) (σ : SignedMeasure M) : Prop :=
  ∃ C A a c α R : ℝ, LandsWith.{v} T σ C A a c α R

namespace LandingApprox
variable (D : LandingApprox.{v} T σ C A a c α R δ)

/-- Finite label measure. Normalization supplies
the finite measure used in integration over labels. -/
instance finiteMeasure : IsFiniteMeasure D.m :=
  ⟨by rw [D.mass]; exact ENNReal.one_lt_top⟩

/-- Delayed integrability. Every approximation
gives a well-defined integral even before the threshold time. -/
theorem integrable {g : M → ℝ} (hg : FlowTest ψ L g) (t : ℝ) :
    Integrable (D.U.delayed ψ T.u T.ν t g) D.m := by
  let _ := T.phase_borel
  exact (D.U.integrable_delayed ψ T.unstable_origin T.mass t hg.measurable hg.bound D.regular).1

/-- Mass error. The total profile integral
approximates the signed mass with the same accuracy exponent. -/
theorem mass_error :
    |σ univ - ∫ b, ∫ x, ∫ s, (D.U.profile b).value x s ∂volume ∂T.ν ∂D.m| ≤ C * δ ^ a := by
  have h := D.estimate 1 _ (FlowTest.one ψ) _ le_rfl
  simpa only [comp_def,signedTest_one,ProfileFamily.delayed,Profile.observe,mul_one] using h

end LandingApprox
end Flows.Framework
