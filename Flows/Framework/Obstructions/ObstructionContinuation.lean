module

public import Flows.Framework.Obstructions.ObstructionLaplaceFormula

/-! # Analytic continuation from exponential decay of a correlation -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
variable {U : ℝ → ℂ} {c C : ℝ} {z A : ℂ}

/-- Measurability on the half-line.
Recover the integrand by undoing the exponential weight at one. -/
theorem laplace_measurable
    (hi : ∀ z : ℂ, 0 < z.re → IntegrableOn (fun t : ℝ => Complex.exp (-z*t) * U t) (Ici 0)) :
    AEStronglyMeasurable U (volume.restrict (Ici 0)) := by
  have hh := (hi 1 (by simp)).aestronglyMeasurable
  have hm : Measurable (fun t : ℝ => Complex.exp t) := by fun_prop
  refine (hm.aestronglyMeasurable.mul hh).congr (.of_forall fun t => ?_)
  simp [← mul_assoc,← Complex.exp_add]

/-- Decay in the enlarged half-plane.
The excess of the real part above the boundary controls integrability. -/
theorem integrable_decay (hm : AEStronglyMeasurable U (volume.restrict (Ici 0)))
    (hd : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-c*t)) (hz : -c < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*t) * U t) (Ici 0) := by
  have hi : Integrable (fun t : ℝ => Real.exp ((-c-z.re)*t)) (volume.restrict (Ici 0)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by linarith) 0)
  refine (hi.const_mul C).mono' (AEStronglyMeasurable.mul (by fun_prop) hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_left (hd t ht) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

/-- Derivative majorant.
Reserve part of the available decay to absorb the extra time factor. -/
theorem decay_derivative_bound {b : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hd : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-c*t))
    {t : ℝ} (ht : 0 ≤ t) (hz : 2*b-c < z.re) :
    ‖Complex.exp (-z*t) * (-(t : ℂ)) * U t‖ ≤ (C/b) * Real.exp (-b*t) := by
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.ofReal_re]
  have he : t ≤ Real.exp (b*t)/b := by
    rw [le_div_iff₀ hb,mul_comm]
    linarith [Real.add_one_le_exp (b*t)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) (hd t ht)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [show Real.exp (-z.re*t) * (Real.exp (b*t)/b) * (C * Real.exp (-c*t)) =
    C/b * (Real.exp (-z.re*t) * Real.exp (b*t) * Real.exp (-c*t)) by ring,
    ← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

/-- Analytic transform of a decaying function.
Differentiate under the integral on a smaller open half-plane around each point. -/
theorem analytic_decay (hm : AEStronglyMeasurable U (volume.restrict (Ici 0)))
    (hd : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ C * Real.exp (-c*t)) :
    AnalyticOnNhd ℂ (fun z => laplace z U) {z | -c < z.re} := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hd 0 le_rfl)
  have ho : IsOpen {z : ℂ | -c < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ ho
  intro z hz
  change -c < z.re at hz
  let b := (z.re+c)/3
  have hb : 0 < b := by unfold b; linarith
  let S := {w : ℂ | 2*b-c < w.re}
  have hs : S ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 2*b-c < z.re by unfold b; linarith)
  let F := fun (w : ℂ) (t : ℝ) => Complex.exp (-w*t) * U t
  let D := fun (w : ℂ) (t : ℝ) => Complex.exp (-w*t) * (-(t : ℂ)) * U t
  let m : Measure ℝ := volume.restrict (Ici 0)
  have he : Integrable (fun t => Real.exp (-b*t)) m :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by linarith) 0)
  have hi : Integrable (F z) m := integrable_decay hm hd hz
  have hh : ∀ᵐ t ∂m, ∀ w ∈ S, ‖D w t‖ ≤ C/b * Real.exp (-b*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht w hw
    exact decay_derivative_bound hb hC hd ht hw
  have hf : ∀ᵐ t ∂m, ∀ w ∈ S, HasDerivAt (fun v => F v t) (D w t) w := by
    refine .of_forall fun t w _ => ?_
    simpa [F,D] using (((hasDerivAt_id' w).neg.mul_const (t : ℂ)).cexp.mul_const (U t))
  have h₁ (w : ℂ) : AEStronglyMeasurable (F w) m :=
    AEStronglyMeasurable.mul (by fun_prop) hm
  have h₂ : AEStronglyMeasurable (D z) m :=
    AEStronglyMeasurable.mul (by fun_prop) hm
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hs (.of_forall h₁) hi h₂ hh (he.const_mul (C/b)) hf).2.differentiableAt.differentiableWithinAt

/-- Continuation of an uncentered correlation.
The constant contributes its quotient by the Laplace variable. -/
theorem continuation (hc : 0 < c)
    (hi : ∀ z : ℂ, 0 < z.re → IntegrableOn (fun t : ℝ => Complex.exp (-z*t) * U t) (Ici 0))
    (hd : ∃ A : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖U t - A‖ ≤ C * Real.exp (-c*t)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | -c < z.re ∧ z ≠ 0} ∧
      ∀ z : ℂ, 0 < z.re → H z = laplace z U := by
  obtain ⟨A,C,hd⟩ := hd
  let V := fun t => U t - A
  have hm : AEStronglyMeasurable V (volume.restrict (Ici 0)) :=
    (laplace_measurable hi).sub aestronglyMeasurable_const
  refine ⟨fun z => laplace z V + A/z,fun z hz =>
    (analytic_decay hm hd z hz.1).add (analyticAt_const.div analyticAt_id hz.2),?_⟩
  intro z hz
  have he : (-z).re < 0 := by simpa
  have hk : Integrable (fun t : ℝ => Complex.exp (-z*t)) (volume.restrict (Ici 0)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_complex_Ioi he 0)
  have hh : (∫ t in Ici (0 : ℝ), Complex.exp (-z*t) * A) = A/z := by
    rw [integral_mul_const,integral_Ici_eq_integral_Ioi,integral_exp_mul_complex_Ioi he]
    simp [div_eq_mul_inv,mul_comm]
  have hv := integrable_decay hm hd (show -c < z.re by linarith)
  dsimp only [laplace]
  rw [← hh,← integral_add hv (hk.mul_const A)]
  apply integral_congr_ae
  exact .of_forall fun t => by simp [V,mul_sub]

end
end Flows.Framework.YoungStructure.Obstruction
