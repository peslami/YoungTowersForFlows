module

public import Flows.Framework.Profiles.PastMoment

/-! # Iteration of conditional exponential bounds -/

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

/-- Measurable stable sum.
Iterate the measurable inverse return. -/
theorem measurable_preceding (n : ℕ) : Measurable (preceding (T := T) n) := by
  let _ := T.countable
  let _ := T.symbols
  have hb := measurable_backward T.strips.inverse
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (T.timeS.comp (measurable_fst.comp hb)).add (ih.comp hb)

/-- Integration on head cylinders. Split the integral
according to the first inverse branch. -/
theorem head_integral (x : X) (f : (ℕ → ι) → ℝ≥0∞) :
    (∫⁻ y, f y ∂V.E.K x) = ∑' i, ∫⁻ y in {y : ℕ → ι | y 0 = i}, f y ∂V.E.K x := by
  let _ := T.countable
  let _ := T.symbols
  let s (i : ι) := {y : ℕ → ι | y 0 = i}
  have hm (i : ι) : MeasurableSet (s i) :=
    (measurable_pi_apply (X := fun _ : ℕ => ι) 0) (measurableSet_singleton i)
  have hd : Pairwise (Function.onFun Disjoint s) :=
    fun _ _ h => disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)
  have hu : (⋃ i, s i) = univ := by ext y; simp [s]
  rw [← lintegral_iUnion hm hd,hu,Measure.restrict_univ]

/-- Conditional moment. Fix the future and
integrate over the full past with its conditional measure. -/
def moment (a : ℝ) (n : ℕ) (x : X) :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (a * preceding (T := T) n (x,y))) ∂V.E.K x

/-- First inverse step. Removing the head of the past
changes the conditional measure to the one at the inverse image. -/
theorem moment_succ (a : ℝ) (n : ℕ) (x : X) :
    V.moment a (n+1) x = ∑' i, ENNReal.ofReal (Real.exp (a * T.B.timeS (T.B.inverse i x))) *
      (ENNReal.ofReal (T.q i x) * V.moment a n (T.B.inverse i x)) := by
  let _ := T.countable
  let _ := T.symbols
  unfold moment
  rw [V.head_integral]
  refine tsum_congr fun i => ?_
  let f (y : ℕ → ι) := ENNReal.ofReal
    (Real.exp (a * preceding (T := T) n (T.B.inverse i x,y)))
  have hf : Measurable f :=
    (measurable_const.mul ((measurable_preceding n).comp
      (measurable_const.prodMk measurable_id))).exp.ennreal_ofReal
  let _ : Nonempty ι := ⟨i⟩
  have ht := V.E.cylinders.remove_head T.strips.positive x i
  have hs := congrArg (fun μ => ∫⁻ y, f y ∂μ) ht
  rw [lintegral_map hf measurable_tail, lintegral_smul_measure, smul_eq_mul] at hs
  rw [← hs, ← lintegral_const_mul (f := fun y => f (tail y)) _ (hf.comp measurable_tail)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ((measurable_pi_apply (X := fun _ : ℕ => ι) 0) (measurableSet_singleton i))] with y hy
  change y 0 = i at hy
  simp only [preceding, elapsed, backward, hy, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, f]

/-- Iteration of a uniform first moment.
Each branch contributes at most the same remaining factor. -/
theorem moment_pow {a : ℝ} {D : ℝ≥0∞} (h : ∀ x, V.moment a 1 x ≤ D)
    (n : ℕ) (x : X) : V.moment a n x ≤ D ^ n := by
  have hz (z : X) : V.moment a 0 z = 1 := by
    simp [moment, preceding, elapsed, V.E.normalized]
  induction n generalizing x with
  | zero => simp [hz]
  | succ n ih =>
    rw [pow_succ',V.moment_succ]
    refine le_trans ?_ (mul_le_mul_left (h x) (D^n))
    rw [V.moment_succ, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i => ?_
    rw [hz, mul_one, mul_assoc]
    gcongr
    apply ih

end
end Realization
end YoungStructure
end Flows.Framework
