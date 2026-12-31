module

public import Flows.Anosov.Visits.VisitsIteration
public import Flows.Framework.Plaques.HolderEnvelope

/-! # Decay for every sufficiently small positive exponent -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

/-- Pointwise change of exponent.
Split at a fixed level of the original exponent. -/
theorem scaled {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ ρ) (x D : ℝ) :
    exp (r*x) ≤ exp (r/ρ*D) + exp (r/ρ*D-D) * exp (ρ*x) := by
  have h : r/ρ * (ρ*x) = r*x := by rw [← mul_assoc,div_mul_cancel₀ _ hρ.ne']
  by_cases hx : ρ*x ≤ D
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (h.symm.trans_le
      (mul_le_mul_of_nonneg_left hx (by positivity)))) (by positivity)
  rw [← exp_add]
  refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
  have hk := mul_le_mul_of_nonneg_right ((div_le_one hρ).mpr hrρ) (sub_nonneg.mpr (le_of_not_ge hx))
  linarith only [h,hk]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Integrated change of exponent.
Use unit mass and the bound at the original exponent. -/
theorem smaller (hμ : μ univ = 1) (hF : Continuous F)
    {r ρ t D : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ ρ)
    (h : moment A μ F ρ t ≤ exp D) :
    moment A μ F r t ≤ 2 * exp (r/ρ*D) := by
  let b := exp (r/ρ*D-D)
  have hi := (moment_integrable (μ := μ) A hF ρ t).const_mul b
  have ha := integral_mono (moment_integrable (μ := μ) A hF r t)
    ((integrable_const (exp (r/ρ*D))).add hi) (fun x => scaled hr hρ hrρ (total A F t x) D)
  simp only [Pi.add_apply] at ha
  rw [integral_add (integrable_const _) hi,integral_const,Measure.real,hμ,ENNReal.toReal_one,
    one_smul,integral_const_mul] at ha
  refine ha.trans ?_
  have hb : b * moment A μ F ρ t ≤ exp (r/ρ*D) :=
    (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq (by rw [← exp_add,sub_add_cancel])
  rw [two_mul]
  exact add_le_add le_rfl hb

/-- Exponential bound under the product estimate.
Obtain a positive rate for every sufficiently small exponent. -/
theorem from_product (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) {α : ℝ} (hα : 0 < α) (hF : Framework.HolderControl F α B)
    (hm : (∫ x, F x ∂μ) < 0) (h : ProductBound A μ F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t, 0 ≤ t →
      (∫ x, exp (ρ * total A F t x) ∂μ) ≤ C * exp (-c*t) := by
  have hc := hF.continuous hα
  obtain ⟨r,D,c,hr,hc',hd⟩ := one_exponent ht he hμ hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hF.nonneg hm h
  refine ⟨r,hr,?_⟩
  rintro ρ ⟨hp,hu⟩
  refine ⟨2*exp (ρ/r*D),ρ/r*c,by positivity,by positivity,fun t ht' => ?_⟩
  apply (smaller hμ hc hp hr hu (hd t ht')).trans_eq
  rw [mul_assoc,← exp_add]
  congr 2
  ring

end Flows.Anosov.Visits
