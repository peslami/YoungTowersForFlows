module

public import Flows.Framework.Mixing.LandingConverse

/-! # Integrating over integer delay levels -/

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
namespace ProfileFamily
variable {w : ℕ → Measure B}

omit [MetricSpace X] [MetricSpace Y] in
/-- Exponential integral of integer delays.
An exponential bound on the measure of each level gives a
finite integral at any smaller positive exponent. -/
theorem delay_integral (U : ProfileFamily B X Y) (hd : c < d)
    (hp : 0 ≤ P) (hw : ∀ i : ℕ, w i univ ≤ ENNReal.ofReal (P * Real.exp (-d*i)))
    (hi : ∀ i : ℕ, ∀ᵐ b ∂w i, U.delay b = i) :
    Integrable (fun b => Real.exp (c * U.delay b)) (Measure.sum w) := by
  refine ⟨(measurable_const.mul U.clock).exp.aestronglyMeasurable,?_⟩
  have hsum := (summable_geometric_of_lt_one (Real.exp_pos (c-d)).le
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hd))).mul_left P
  unfold HasFiniteIntegral
  rw [lintegral_sum_measure]
  refine lt_of_le_of_lt (b := ∑' i : ℕ, ENNReal.ofReal (P * Real.exp (c-d)^i)) ?_ ?_
  · apply tsum_le_tsum
    intro i
    have he : (∫⁻ b, ‖Real.exp (c * U.delay b)‖ₑ ∂w i) =
        ENNReal.ofReal (Real.exp (c*i)) * w i univ := by
      rw [← lintegral_const]
      apply lintegral_congr_ae
      filter_upwards [hi i] with b hb
      rw [hb,Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    dsimp only
    rw [he]
    refine (mul_le_mul_right (hw i) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_left_comm,← Real.exp_add,
      ← Real.exp_nat_mul]
    rw [show c*i + -d*i = (i : ℝ)*(c-d) by ring]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_lt_top

/-- Assembly of the label measure. Each level
measure is on the common label space and includes the tower
normalization. Only the sum of the levels must represent the
invariant mean. -/
theorem represents (U : ProfileFamily B X Y) (hd : 0 < d)
    (hp : 0 ≤ P) (hw : ∀ i : ℕ, w i univ ≤ ENNReal.ofReal (P * Real.exp (-d*i)))
    (hi : ∀ i : ℕ, ∀ᵐ b ∂w i, U.delay b = i)
    (hu : ∀ b, (U.profile b).Regular K α R)
    (he : ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
      (∑' i, ∫ b, U.delayed ψ T.u T.ν t g b ∂w i) = ∫ x, g x ∂μ) :
    Represents T μ U (Measure.sum w) K α R (d/2) := by
  have hf := U.delay_integral (half_lt_self hd) hp hw hi
  refine ⟨hu,half_pos hd,hf,?_⟩
  intro L g hg t ht
  let _ := T.phase_borel
  have hm : Integrable (fun _ => (1 : ℝ)) (Measure.sum w) :=
    hf.mono' measurable_const.aestronglyMeasurable
      (Eventually.of_forall fun b => by
        rw [norm_one,Real.one_le_exp_iff]
        exact mul_nonneg (half_pos hd).le (U.nonneg b))
  let _ : IsFiniteMeasure (Measure.sum w) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hm
  rw [integral_sum_measure (U.integrable_delayed ψ T.unstable_origin T.mass t hg.measurable
    hg.bound hu).1]
  exact he L g hg t ht

end ProfileFamily

/-- Landing equivalence with the two plaque
inputs. The forward implication uses decay of regular profiles.
The converse uses only a representation of the invariant mean. -/
theorem landing_iff (V : T.Realization)
    (hp : ∀ α R : ℝ, 0 < α → α ≤ 1 → 1 ≤ R →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ PlaqueRate T V.phaseMeasure α R P d)
    (h : Represents T V.phaseMeasure U m K α R c) :
    Lands.{v} T σ ↔ Equidistributes ψ V.phaseMeasure σ :=
  ⟨fun hl => hl.equidistributes V hp,h.landing V.phase_invariant.1⟩
end Flows.Framework
