module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Conditional entropy of a finite measurable partition -/

@[expose] public section

open MeasureTheory Filter Real Set
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} {a : X → D} {b : X → E}

/-- Indicator of one cell of the labeling. -/
def ind (a : X → D) (d : D) := (a ⁻¹' {d}).indicator (fun _ => (1:ℝ))

/-- Conditional entropy, with zero contribution from a vanishing weight. -/
def H (μ : Measure X) (m : MeasurableSpace X) [Fintype D] (a : X → D) :=
  ∑ d, ∫ x, Real.negMulLog (μ[ind a d | m] x) ∂μ

omit mX in
@[simp] theorem ind_apply (a : X → D) (d : D) (x : X) [DecidableEq D] :
    ind a d x = if a x = d then 1 else 0 := by simp [ind, Set.indicator]

omit mX in
theorem ind_mem (a : X → D) (d : D) (x : X) : ind a d x ∈ Icc (0:ℝ) 1 := by
  classical
  rw [ind_apply]
  split <;> simp

variable [IsProbabilityMeasure μ]

theorem integrable_phi {f : X → ℝ} (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1) :
    Integrable (negMulLog ∘ f) μ := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_negMulLog.comp_aestronglyMeasurable
    hf.aestronglyMeasurable) ?_
  filter_upwards [h] with x hx
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (negMulLog_nonneg hx.1 hx.2)]
  exact (negMulLog_le_one_sub_self hx.1).trans (sub_le_self _ hx.1)

variable [MeasurableSpace D] [MeasurableSingletonClass D]

theorem integrable_ind (ha : Measurable a) (d : D) : Integrable (ind a d) μ :=
  (integrable_const (1:ℝ)).indicator (ha (measurableSet_singleton d))

theorem weight_mem (hm : m ≤ mX) (ha : Measurable a) (d : D) :
    ∀ᵐ x ∂μ, μ[ind a d | m] x ∈ Icc (0:ℝ) 1 := by
  have h : μ[ind a d | m] ≤ᵐ[μ] μ[fun _ => (1:ℝ) | m] :=
    condExp_mono (integrable_ind ha d) (integrable_const _) (Eventually.of_forall fun x =>
      (ind_mem a d x).2)
  rw [condExp_const hm] at h
  exact (condExp_nonneg (m:=m) (μ:=μ) (f:=ind a d) (Eventually.of_forall fun x =>
    (ind_mem a d x).1)).and h

theorem integrable_weight (hm : m ≤ mX) (ha : Measurable a) (d : D) :
    Integrable (negMulLog ∘ μ[ind a d | m]) μ :=
  integrable_phi integrable_condExp (weight_mem hm ha d)

theorem H_nonneg [Fintype D] (hm : m ≤ mX) (ha : Measurable a) : 0 ≤ H μ m a := by
  apply Finset.sum_nonneg
  intro d _
  exact integral_nonneg_of_ae ((weight_mem (μ:=μ) hm ha d).mono fun _ h => negMulLog_nonneg h.1 h.2)

end FlowEntropy
end
