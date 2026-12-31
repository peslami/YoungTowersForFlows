module

public import Flows.Framework.Plaques.LipschitzPlaques

/-! # Correlation estimates by integration of plaque profiles -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
variable {B : Type v} [MeasurableSpace B] {m : Measure B} {U : ProfileFamily B X Y}
variable {f : M → ℝ} {β γ J : ℝ}

/-- Representation of a density. The
label measure includes the normalization of the tower. The
profiles and delays may depend on the initial density. -/
structure DensityRepresentation (T : YoungStructure ψ X Y ι) (μ : Measure M)
    (f : M → ℝ) (U : ProfileFamily B X Y) (m : Measure B) (K α R c J : ℝ) : Prop where
  regular : ∀ b, (U.profile b).Regular K α R
  finite : Integrable (fun b => Real.exp (c * U.delay b)) m
  delay : (∫ b, Real.exp (c * U.delay b) ∂m) ≤ J
  identity : ∀ L g, HolderControl g 1 L → ∀ t : ℝ, 0 ≤ t →
    (∫ b, U.delayed ψ T.u T.ν t g b ∂m) = ∫ x, f x * g (ψ.act t x) ∂μ

namespace DensityRepresentation
variable (D : DensityRepresentation T μ f U m K α R c J)
include D

/-- Mass identity. The constant test cancels
the delay and the choice of unstable origin. -/
theorem mass : (∫ b, (U.profile b).mass T.ν ∂m) = ∫ x, f x ∂μ := by
  simpa [ProfileFamily.delayed,Profile.observe,Profile.mass] using
    D.identity 1 _ (FlowTest.one ψ).holder 0 le_rfl

/-- Correlation for a represented density.
The reduced plaque rate is absorbed by the exponential integral
of the delay. -/
theorem estimate [IsFiniteMeasure m] (hp : LipschitzPlaqueRate T μ α R P d)
    (hm : μ univ = 1) (hk : 0 < K) (hr : 1 ≤ R)
    (hq : 0 < q) (hd : q ≤ d) (hc : q ≤ c) (hg : HolderControl g 1 L) (ht : 0 ≤ t) :
    ‖correlation ψ μ f g t‖ ≤ max P (2*(1+2*R)) * K * L * Real.exp (-q*t) * J := by
  let _ := T.phase_borel
  have hl := hg.nonneg
  let E := max P (2*(1+2*R)) * K * L * Real.exp (-q*t)
  have he : 0 ≤ E := by unfold E; positivity
  have hi := (U.integrable_delayed (m := m) ψ T.unstable_origin T.mass t
    (hg.continuous one_pos).measurable
    (fun x => (show |g x| ≤ L by simpa using hg.bound x)) D.regular).1
  have hu : Integrable (fun b => (U.profile b).mass T.ν) m := by
    apply (U.integrable_delayed ψ T.unstable_origin T.mass t measurable_const
      (FlowTest.one ψ).bound D.regular).1.congr
    exact Eventually.of_forall fun b => by simp [ProfileFamily.delayed,Profile.observe,Profile.mass]
  rw [correlation,← D.identity L g hg t ht,← D.mass,← integral_mul_const,
    ← integral_sub hi (hu.mul_const _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hi.sub (hu.mul_const _)).norm (D.finite.const_mul E) ?_).trans ?_
  · intro b
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    refine (hp.reduce hm hq hd _ _ (D.regular b) L g hg (t-U.delay b)).trans ?_
    rw [show -q*(t-U.delay b) = -q*t + q*U.delay b by ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hc (U.nonneg b))) he
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left D.delay he

end DensityRepresentation
end Flows.Framework
