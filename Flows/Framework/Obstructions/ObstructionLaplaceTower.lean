module

public import Flows.Framework.Obstructions.ObstructionLaplaceHeight
public import Flows.Framework.Sections.SectionIntegral

/-! # Absolute convergence and integration over the suspension -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Tower
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)
    {χ : ℝ → ℝ} {z : ℂ} {F G : P → ℂ}

/-- Joint integrability.
The majorant depends only on the time variable. -/
theorem joint_flight (μ : Measure (P × ℝ)) [IsFiniteMeasure μ]
    (h : Cutoff χ D.c) (hF : Measurable F) (hf : ∀ p, ‖F p‖ ≤ 1)
    (hG : Measurable G) (hg : ∀ p, ‖G p‖ ≤ 1) (hz : 0 < z.re) :
    Integrable (uncurry (flight D χ F G z)) (μ.prod (volume.restrict (Ici 0))) := by
  have hi : Integrable (fun x : ℝ => Complex.exp (-z * x)) (volume.restrict (Ici 0)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_complex_Ioi (show (-z).re < 0 by simpa) 0)
  refine (hi.comp_snd μ).mono ?_ (.of_forall fun w => flight_bound D h hf hg z _ _)
  have hm : Measurable (fun x : (P × ℝ) × ℝ => D.flow.act x.2 x.1) :=
    D.flow.measurable.comp (measurable_snd.prodMk measurable_fst)
  unfold uncurry flight
  exact (Measurable.mul (by fun_prop) (((measurable_test h hF).comp measurable_fst).mul
    ((measurable_test h hG).comp hm))).aestronglyMeasurable

/-- Time and suspension variables.
The inner integral is the bilinear correlation before centering. -/
theorem flight_swap (μ : Measure (P × ℝ)) [IsFiniteMeasure μ]
    (h : Cutoff χ D.c) (hF : Measurable F) (hf : ∀ p, ‖F p‖ ≤ 1)
    (hG : Measurable G) (hg : ∀ p, ‖G p‖ ≤ 1) (hz : 0 < z.re) :
    let u := fun t => ∫ w, test χ F w * test χ G (D.flow.act t w) ∂μ
    IntegrableOn (fun t : ℝ => Complex.exp (-z*t) * u t) (Ici 0) ∧
      laplace z u = ∫ w, (∫ t in Ici (0 : ℝ), flight D χ F G z w t) ∂μ := by
  have hi := joint_flight D μ h hF hf hG hg hz
  have he (t : ℝ) : (∫ w, flight D χ F G z w t ∂μ) =
      Complex.exp (-z*t) * ∫ w, test χ F w * test χ G (D.flow.act t w) ∂μ :=
    integral_const_mul _ _
  constructor
  · exact hi.integral_prod_right.congr (.of_forall he)
  · unfold laplace
    rw [integral_congr_ae (.of_forall fun t => (he t).symm)]
    exact (integral_integral_swap hi).symm

/-- Integral before normalization.
The zero-return term uses both phases at the initial point. -/
theorem flight_region (m : Measure P) [IsFiniteMeasure m] (hr : Integrable D.r m)
    (h : Cutoff χ D.c) (hF : Measurable F) (hf : ∀ p, ‖F p‖ ≤ 1)
    (hG : Measurable G) (hg : ∀ p, ‖G p‖ ≤ 1) (hz : 0 < z.re) :
    (∫ w in region D.r, (∫ t in Ici (0 : ℝ), flight D χ F G z w t) ∂m.prod volume) =
      baseline χ z * (∫ p, F p * G p ∂m) + cutoffTransform χ z * cutoffTransform χ (-z) *
        ∑' n, ∫ p, arrivalTerm D.R D.r F G z n p ∂m := by
  let _ := SectionMap.finite_region_of_roof D.measurable hr
  have hi := (joint_flight D ((m.prod volume).restrict (region D.r)) h hF hf hG hg hz).integral_prod_left
  simp only [uncurry_apply_pair] at hi
  have hm := measurable_region D.measurable
  have hb : Integrable (fun p => F p * G p) m :=
    Integrable.of_bound (hF.mul hG).aestronglyMeasurable 1 (.of_forall fun p => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _))
  obtain ⟨ha,hs⟩ := arrival_series D (m := m) hF hf hG hg hz
  rw [← integral_indicator hm,integral_prod _ ((integrable_indicator_iff hm).mpr hi),
    hs.tsum_eq,← integral_const_mul,← integral_const_mul,← integral_add
      (hb.const_mul _) (ha.const_mul _)]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  change (∫ s, (Ico 0 (D.r p)).indicator
    (fun u => ∫ t in Ici (0 : ℝ), flight D χ F G z (p,u) t) s) = _
  rw [integral_indicator measurableSet_Ico]
  exact flight_height D h hf hG hg hz p

end
end Flows.Framework.YoungStructure.Obstruction
