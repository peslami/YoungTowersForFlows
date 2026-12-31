module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Integration under an exponential bound for section delays -/

@[expose] public section
open Set Real MeasureTheory Filter
noncomputable section
namespace Flows.Framework.SectionVisits

/-- Exponential tail on an arithmetic progression.
The bound is required only for sufficiently large indices. -/
theorem roof_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {τ : X → ℝ} (hm : Measurable τ) {A D B c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ht : ∀ᶠ n : ℕ in atTop, μ.real {x | A+D*n < τ x} ≤ B*exp (-c*n)) :
    ∃ r > 0, Integrable (fun x => exp (r*τ x)) μ := by
  let r := c/(2*D)
  have hr : 0 < r := by unfold r; positivity
  have hs : r*D-c < 0 := by
    unfold r
    field_simp
    linarith
  let E := fun n : ℕ => {x | A+D*n < τ x ∧ τ x ≤ A+D*((n:ℝ)+1)}
  let f := fun x => exp (r*τ x)
  have hf : Measurable f := (measurable_const.mul hm).exp
  have hf' (x) : ‖f x‖ = f x := Real.norm_of_nonneg (exp_pos _).le
  have hb (b : ℝ) {F : Set X} (he : MeasurableSet F) (h : ∀ x ∈ F, τ x ≤ b) :
      IntegrableOn f F μ := by
    apply (integrableOn_const (C := exp (r*b)) (measure_ne_top μ F)).mono'
      hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem he] with x hx
    rw [hf']
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h x hx) hr.le)
  have hE (n) : MeasurableSet (E n) :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hi (n : ℕ) : IntegrableOn f (E n) μ :=
    hb _ (hE n) (fun _ h => h.2)
  have hu : {x | τ x ≤ A} ∪ ⋃ n, E n = univ := by
    ext x
    refine iff_of_true ?_ (mem_univ _)
    obtain ⟨n,hn⟩ := exists_nat_gt ((τ x-A)/D)
    rw [div_lt_iff₀' hD] at hn
    have h : ∃ n : ℕ, τ x ≤ A + D*n := ⟨n,by linarith only [hn]⟩
    have hm' := Nat.find_spec h
    generalize he : Nat.find h = k at hm'
    cases k with
    | zero => left; simpa using hm'
    | succ k =>
      right
      exact mem_iUnion.mpr ⟨k,lt_of_not_ge (Nat.find_min h (by omega : k < Nat.find h)),
        by simpa using hm'⟩
  refine ⟨r,hr,?_⟩
  change Integrable f μ
  rw [← integrableOn_univ,← hu,integrableOn_union]
  refine ⟨hb A (measurableSet_le hm measurable_const) (fun _ h => h),
    integrableOn_iUnion_of_summable_integral_norm hi ?_⟩
  have hh := (Real.summable_exp_nat_mul_iff.mpr hs).mul_left (B*exp (r*(A+D)))
  refine hh.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht] with n hn
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  let b := exp (r*(A+D*((n:ℝ)+1)))
  have h₁ : μ.real (E n) ≤ B*exp (-c*n) :=
    (measureReal_mono (show E n ⊆ {x | A+D*n < τ x} from fun _ h => h.1)).trans hn
  have h₂ : IntegrableOn (fun _ => b) (E n) μ := integrableOn_const (measure_ne_top _ _)
  refine (integral_mono_ae (hi n).norm h₂ ?_).trans ?_
  · filter_upwards [ae_restrict_mem (hE n)] with x hx
    rw [hf']
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hr.le)
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add,mul_assoc,← exp_add]
  congr 2
  ring

end Flows.Framework.SectionVisits
