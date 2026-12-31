module

public import Flows.Framework.Mixing.ProfileScaling

/-! # Normalization of a delayed representation of the invariant measure -/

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

/-- Representation by a finite label measure.
This is the constant-density case needed from Lemma 10.2. The
normalizing factor of the tower can be included in the label
measure. Only nonnegative observation times are needed. -/
structure Represents (T : YoungStructure ψ X Y ι) (μ : Measure M)
    (U : ProfileFamily B X Y) (m : Measure B) (K α R c : ℝ) : Prop where
  regular : ∀ b, (U.profile b).Regular K α R
  positive : 0 < c
  delay : Integrable (fun b => Real.exp (c * U.delay b)) m
  identity : ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
    (∫ b, U.delayed ψ T.u T.ν t g b ∂m) = ∫ x, g x ∂μ

namespace Represents
variable (h : Represents T μ U m K α R c)
include h

/-- Finite labels. The exponential of the delay
dominates one everywhere. -/
theorem finite : IsFiniteMeasure m := by
  apply (integrable_const_iff_isFiniteMeasure (μ := m) (one_ne_zero : (1 : ℝ) ≠ 0)).mp
  exact h.delay.mono' measurable_const.aestronglyMeasurable
    (Eventually.of_forall fun b => by
      rw [norm_one,Real.one_le_exp_iff]
      exact mul_nonneg h.positive.le (U.nonneg b))

/-- Positive label mass. Testing the representation
against the constant one excludes the zero label measure. -/
theorem nonzero (hm : μ univ = 1) : m univ ≠ 0 := by
  intro he
  have ht := h.identity 1 _ (FlowTest.one ψ) 0 le_rfl
  rw [Measure.measure_univ_eq_zero.mp he] at ht
  simp [Measure.real,hm] at ht

/-- Normalization with signed mass. Divide the
label measure by its mass and multiply the profiles by that
mass times the desired signed mass. -/
theorem normalized (hm : μ univ = 1) (a : ℝ) (hg : FlowTest ψ L g) (ht : 0 ≤ t) :
    (∫ b, (U.scale (a * m.real univ)).delayed ψ T.u T.ν t g b ∂(m univ)⁻¹ • m) =
      a * ∫ x, g x ∂μ := by
  let _ := h.finite
  have hpos := ENNReal.toReal_pos (h.nonzero hm) (measure_ne_top m univ)
  simp only [ProfileFamily.delayed_scale,integral_smul_measure,integral_const_mul,
    smul_eq_mul,ENNReal.toReal_inv,h.identity L g hg t ht,Measure.real]
  field_simp

end Represents
end Flows.Framework
