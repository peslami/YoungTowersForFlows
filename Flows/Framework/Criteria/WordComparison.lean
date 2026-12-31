module

public import Flows.Framework.Towers.WordGibbs
public import Flows.Framework.InvariantDensity.LogRegular

/-! # Comparing the two endpoint measures of an inverse word -/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
namespace Flows.Framework.YoungStructure
open Past
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)

/-- Restriction to a word. Pulling the test set back
along the inverse word leaves the whole weight inside the integral. -/
theorem word_restriction (w : List ι) (A : Set X) (ha : MeasurableSet A) :
    T.ν (A ∩ wordStrip T.F T.A w) =
      ∫⁻ x in T.B.back w ⁻¹' A, ENNReal.ofReal (weight T.B T.q w x) ∂T.ν := by
  rw [← Measure.restrict_apply ha,← lintegral_indicator_one ha,
    T.strips.word_change w (A.indicator 1) (measurable_const.indicator ha),
    ← lintegral_indicator ((T.strips.back_measurable w) ha)]
  apply lintegral_congr
  intro x
  by_cases h : T.B.back w x ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (show x ∈ T.B.back w ⁻¹' A from h),Pi.one_apply,mul_one]
  · rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ T.B.back w ⁻¹' A from h),mul_zero]

/-- Two-sided comparison with cylinder mass.
The logarithmic constant is independent of the length of the word. -/
theorem word_weight_bounds (w : List ι) (x : X) :
    let K := ENNReal.ofReal (Real.exp (distortionBound T.lam T.ζ T.C))
    ENNReal.ofReal (weight T.B T.q w x) ≤ K * T.ν (wordStrip T.F T.A w) ∧
      T.ν (wordStrip T.F T.A w) ≤ K * ENNReal.ofReal (weight T.B T.q w x) := by
  intro K
  have h : LogRegular (weight T.B T.q w) T.ζ (distortionBound T.lam T.ζ T.C) :=
    ⟨weight_pos T.B T.q T.distortion.positive w,T.distortion.finite w⟩
  have he := T.word_restriction w univ MeasurableSet.univ
  rw [univ_inter,preimage_univ,Measure.restrict_univ] at he
  rw [he]
  refine ⟨h.upper T.distortion.diameter T.distortion.exponent T.distortion.geometric.1
    T.mass x,?_⟩
  have hc := lintegral_const (μ := T.ν) (K * ENNReal.ofReal (weight T.B T.q w x))
  rw [T.mass,mul_one] at hc
  rw [← hc]
  apply lintegral_mono
  intro z
  dsimp only [K]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (h.global T.distortion.diameter T.distortion.exponent
    T.distortion.geometric.1 z x)

/-- Word comparison. The same constant works for
the forward image of a restricted cylinder and the pullback by
the inverse branch, including the empty word. -/
theorem word_comparison :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w : List ι, 0 < T.ν (wordStrip T.F T.A w) ∧
      ∀ A : Set X, MeasurableSet A →
      T.ν (wordStrip T.F T.A w ∩ T.F^[w.length] ⁻¹' A) ≤
        ENNReal.ofReal K * T.ν (wordStrip T.F T.A w) * T.ν A ∧
      T.ν (T.B.back w ⁻¹' A) * T.ν (wordStrip T.F T.A w) ≤
        ENNReal.ofReal K * T.ν (A ∩ wordStrip T.F T.A w) := by
  refine ⟨Real.exp (distortionBound T.lam T.ζ T.C),
    Real.one_le_exp_iff.mpr T.distortion.geometric.1,fun w => ⟨?_,?_⟩⟩
  · obtain ⟨x⟩ := nonempty_of_measure_ne_zero (T.mass.trans_ne one_ne_zero)
    have h := (ENNReal.ofReal_pos.mpr (weight_pos T.B T.q T.distortion.positive w x)).trans_le
      (T.word_weight_bounds w x).1
    exact pos_of_mul_pos_right h bot_le
  intro A ha
  constructor
  · have he : T.B.back w ⁻¹' (T.F^[w.length] ⁻¹' A) = A := by
      ext x
      rw [mem_preimage,mem_preimage,T.strips.word_right]
    rw [inter_comm,T.word_restriction _ _ ((T.strips.invariant.measurable.iterate _) ha),
      he,← setLIntegral_const]
    exact lintegral_mono fun x => (T.word_weight_bounds w x).1
  · rw [T.word_restriction _ _ ha,mul_comm (T.ν _),← setLIntegral_const,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => (T.word_weight_bounds w x).2

end Flows.Framework.YoungStructure
