module

public import Flows.Anosov.Visits.VisitsTerminal

/-! # Signed observables and Jacobian powers -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {δ α : ℝ}

/-- Signed observable.
Subtract the parameter after choosing a sign. -/
def signed (F : M → ℝ) (δ : ℝ) (a : Bool) (x : M) :=
  (if a then F x else -F x) - δ

/-- Choice of parameter.
Require a positive subtraction only in the zero mean case. -/
def Regime (m δ : ℝ) :=
  (m < 0 ∧ δ = 0) ∨ (m = 0 ∧ 0 < δ)

omit [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Hölder control.
Use the same enlarged constant for both signs. -/
theorem signed_holder (h : Framework.HolderControl F α B) (δ : ℝ) (a : Bool) :
    Framework.HolderControl (signed F δ a) α (B+|δ|) := by
  refine ⟨add_nonneg h.nonneg (abs_nonneg _), ?_, ?_⟩
  · intro x
    apply (norm_sub_le _ _).trans
    cases a <;> simpa [Real.norm_eq_abs] using h.bound x
  intro x y
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg δ))
    (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  unfold signed
  rw [sub_sub_sub_cancel_right]
  cases a
  · simpa only [Bool.false_eq_true,ite_false,neg_sub_neg,norm_sub_rev] using h.variation y x |>.trans_eq (by rw [dist_comm])
  simpa using h.variation x y

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- Negativity of the mean.
Use the negative sign only if the original mean vanishes. -/
theorem signed_negative (hμ : μ univ = 1) (hf : Integrable F μ)
    (hm : Regime (∫ x, F x ∂μ) δ) (a : Bool)
    (ha : a = true ∨ (∫ x, F x ∂μ) = 0) :
    (∫ x, signed F δ a x ∂μ) < 0 := by
  have h : μ.real univ = 1 := by simp [Measure.real,hμ]
  cases a
  · simp only [signed,Bool.false_eq_true,ite_false]
    erw [integral_sub hf.neg (integrable_const _),integral_neg,integral_const,h,one_smul]
    rcases hm with ⟨hm,rfl⟩ | ⟨hm,hd⟩
    · exact (hm.ne (ha.resolve_left (by decide))).elim
    linarith
  simp only [signed,ite_true]
  rw [integral_sub hf (integrable_const _),integral_const,h,one_smul]
  rcases hm with ⟨hm,rfl⟩ | ⟨hm,hd⟩ <;> linarith

omit [MeasurableSpace M] [BorelSpace M] in
/-- Jacobian identity.
Identify each signed exponential using the integral formula for the Jacobian. -/
theorem signed_identity (A : Flow M) (hF : Continuous F) {t ρ J : ℝ} {x : M}
    (hj : J = exp (total A F t x)) (a : Bool) :
    future A (signed F δ a) ρ t x =
      (exp (-δ*t) * (if a then J else J⁻¹))^ρ := by
  have hi : IntervalIntegrable (fun s => F (A.act s x)) volume 0 t :=
    (hF.comp (A.joint.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  rw [hj]
  unfold future total signed
  cases a
  · simp only [Bool.false_eq_true,ite_false]
    erw [intervalIntegral.integral_sub hi.neg intervalIntegrable_const,
      intervalIntegral.integral_neg,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      ← exp_neg,← exp_add,← exp_mul]
    congr 1
    ring
  simp only [ite_true]
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,← exp_add,← exp_mul]
  congr 1
  ring


end Flows.Anosov.Visits
