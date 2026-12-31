module

public import Flows.Framework.Plaques.DelayMeasure

/-! # Tail of the preceding return and finiteness of the label measure -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}
local notation "B" => ℕ × (ℕ → ι)

/-- Past marginal tail. Integrate the exponential
of the excess over the threshold, with the original positive exponent. -/
theorem previous_tail (ht : T.ExponentialTail) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i : ℕ, V.E.m.snd {y | (i:ℝ) < V.previousTime y} ≤
      ENNReal.ofReal (C * Real.exp (-c*i)) := by
  obtain ⟨c,hc,h⟩ := ht
  have hi := V.previous_integrable hc h
  let C := ∫ y, Real.exp (c * V.previousTime y) ∂V.E.m.snd
  refine ⟨max 1 C,c,lt_max_of_lt_left zero_lt_one,hc,fun i => ?_⟩
  have hh := hi.mul_const (Real.exp (-c*i))
  refine (hh.measure_le_integral (Eventually.of_forall fun y =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_).trans ?_
  · intro y hy
    change (i:ℝ) < V.previousTime y at hy
    rw [← Real.exp_add,Real.one_le_exp_iff]
    nlinarith
  rw [integral_mul_const]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ C)
    (Real.exp_pos _).le)

/-- Finite labels. The exponential dominates one
at every nonnegative delay. -/
theorem finite_labels (ht : T.ExponentialTail) : IsFiniteMeasure V.labels := by
  obtain ⟨c,hc,hi⟩ := V.label_moment ht
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  refine hi.mono' measurable_const.aestronglyMeasurable (Eventually.of_forall fun b => ?_)
  rw [norm_one,Real.one_le_exp_iff]
  positivity

/-- Inactive levels. If the delay reaches the
previous return time, the profile vanishes at every height. -/
theorem inactive_value (f : M → ℝ) (i : ℕ) (y : ℕ → ι)
    (hi : V.previousTime y ≤ i) (x : X) (s : ℝ) : V.levelValue f i y x s = 0 := by
  apply indicator_of_notMem
  rintro ⟨h,k⟩
  rw [max_le_iff] at h
  linarith

end
end Realization
end YoungStructure
end Flows.Framework
