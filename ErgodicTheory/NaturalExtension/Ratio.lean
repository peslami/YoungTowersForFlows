module

public import ErgodicTheory.NaturalExtension.WordDistortion
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Density relative to a fixed future

The ratio of the two masses of the cylinder around a past has a positive
limit, uniformly bounded above and below. We use a fixed reference future
so that these bounds also yield joint measurability.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Flows.Framework.Past
variable {ι X Y : Type*} {B : BranchData X Y ι} {q : ι → X → ℝ}
    {lam ζ C : ℝ}

/-- Cylinder ratio. The numerator uses the future
\`x\` and the denominator uses the reference future \`z\`. -/
noncomputable def ratioAt (B : BranchData X Y ι) (q : ι → X → ℝ)
    (z : X) (n : ℕ) (x : X) (u : ℕ → ι) :=
  weight B q (pastWord u n) x / weight B q (pastWord u n) z

/-- Relative density. The exponential of the series
gives a positive function at every future and past. -/
noncomputable def ratio (B : BranchData X Y ι) (q : ι → X → ℝ)
    (z x : X) (u : ℕ → ι) := Real.exp (logRatio B q x z u)

section
variable [MetricSpace X]

/-- Uniform log bound. This is where the diameter bound
enters the comparison of complete measures. -/
theorem Distortion.log_bound (h : Distortion B q lam ζ C) (x y : X) (u : ℕ → ι) :
    |logRatio B q x y u| ≤ distortionBound lam ζ C :=
  (h.bound x y u).trans (mul_le_of_le_one_right h.geometric.1
    (Real.rpow_le_one dist_nonneg (h.diameter _ _) h.exponent.le))

/-- Density bounds. Both constants are uniform over the
reference future as well. -/
theorem Distortion.ratio_bounds (h : Distortion B q lam ζ C) (z x : X) (u : ℕ → ι) :
    Real.exp (-distortionBound lam ζ C) ≤ ratio B q z x u ∧
    ratio B q z x u ≤ Real.exp (distortionBound lam ζ C) :=
  ⟨Real.exp_le_exp.mpr (abs_le.mp (h.log_bound x z u)).1,
    Real.exp_le_exp.mpr (abs_le.mp (h.log_bound x z u)).2⟩

/-- Finite ratio as an exponential. Positivity ensures
that no denominator vanishes. -/
theorem Distortion.ratioAt_eq (h : Distortion B q lam ζ C) (z x : X)
    (u : ℕ → ι) (n : ℕ) :
    ratioAt B q z n x u = Real.exp (Real.log (weight B q (pastWord u n) x) -
      Real.log (weight B q (pastWord u n) z)) := by
  rw [Real.exp_sub,Real.exp_log (weight_pos B q h.positive _ _),
    Real.exp_log (weight_pos B q h.positive _ _)]
  rfl

/-- Majorant for the finite ratios. This single bound
applies to the complete sequence of integrands. -/
theorem Distortion.ratioAt_le (h : Distortion B q lam ζ C) (z x : X)
    (u : ℕ → ι) (n : ℕ) :
    ratioAt B q z n x u ≤ Real.exp (distortionBound lam ζ C) := by
  rw [h.ratioAt_eq,Real.exp_le_exp]
  exact (le_abs_self _).trans ((h.finite _ _ _).trans (mul_le_of_le_one_right
    h.geometric.1 (Real.rpow_le_one dist_nonneg (h.diameter _ _) h.exponent.le)))

/-- Pointwise convergence of cylinder ratios. This holds
even at a past outside the domain of the projection to the original box. -/
theorem Distortion.ratioAt_limit (h : Distortion B q lam ζ C)
    (z x : X) (u : ℕ → ι) :
    Tendsto (fun n => ratioAt B q z n x u) atTop (𝓝 (ratio B q z x u)) := by
  simp_rw [h.ratioAt_eq]
  exact (Real.continuous_exp.tendsto _).comp (h.limit x z u)

/-- One-sided exponential difference. The tangent
inequality at zero controls the difference by the larger exponential. -/
theorem exp_diff_le {a b M : ℝ} (ha : a ≤ M) :
    Real.exp a - Real.exp b ≤ Real.exp M * |a - b| := by
  have e : (b - a + 1) * Real.exp a ≤ Real.exp b := by
    have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
    rwa [← Real.exp_add,sub_add_cancel] at t
  calc
    _ ≤ Real.exp a * (a - b) := by linarith
    _ ≤ Real.exp a * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg _)

/-- Uniform Hölder bound. The reference future cancels
in the difference of the logarithms. -/
theorem Distortion.ratio_holder (h : Distortion B q lam ζ C) (z x y : X) (u : ℕ → ι) :
    |ratio B q z x u - ratio B q z y u| ≤
      Real.exp (distortionBound lam ζ C) * distortionBound lam ζ C * dist x y ^ ζ := by
  have he (a b : X) : ratio B q z a u - ratio B q z b u ≤
      Real.exp (distortionBound lam ζ C) * distortionBound lam ζ C * dist a b ^ ζ := by
    refine (exp_diff_le (b := logRatio B q b z u)
      (abs_le.mp (h.log_bound a z u)).2).trans ?_
    rw [h.difference,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound _ _ _) (Real.exp_pos _).le
  exact abs_sub_le_iff.mpr ⟨he x y,by simpa only [dist_comm y x] using he y x⟩

end

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace X]

omit [MeasurableSingletonClass ι] [Countable ι] in
/-- Measurable finite prefix. A prefix depends on
finitely many coordinate projections. -/
theorem word_measurable (n : ℕ) : Measurable (fun u : ℕ → ι => fun j : Fin n => u j) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

/-- Measurable finite ratios. Each finite word is one
of a countable set of branch choices. -/
theorem ratioAt_measurable (hf : ∀ i, Measurable (B.inverse i))
    (hq : ∀ i, Measurable (q i)) (z : X) (n : ℕ) :
    Measurable fun p : X × (ℕ → ι) => ratioAt B q z n p.1 p.2 := by
  have hw : Measurable (fun p : (Fin n → ι) × X => weight B q (List.ofFn p.1) p.2) :=
    measurable_from_prod_countable_right fun v => weight_measurable B q hf hq (List.ofFn v)
  have hp : Measurable (fun p : X × (ℕ → ι) => fun j : Fin n => p.2 j) :=
    (word_measurable n).comp measurable_snd
  exact (hw.comp (hp.prodMk measurable_fst)).div (hw.comp (hp.prodMk (measurable_const (a := z))))

/-- Joint measurability. Take the limit of the
measurable finite ratios at every point of the product. -/
theorem Distortion.ratio_measurable [MetricSpace X] (h : Distortion B q lam ζ C)
    (hf : ∀ i, Measurable (B.inverse i)) (hq : ∀ i, Measurable (q i)) (z : X) :
    Measurable fun p : X × (ℕ → ι) => ratio B q z p.1 p.2 :=
  measurable_of_tendsto_metrizable (ratioAt_measurable hf hq z)
    (tendsto_pi_nhds.mpr fun p => h.ratioAt_limit z p.1 p.2)

end Flows.Framework.Past
