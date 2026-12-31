import Flows.Billiards3D.Flow.Descend
import Flows.Billiards3D.Flow.VolumeSigned

/-! # MotionArc -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


open Volume
local notation "X" => E3 × E3

open scoped ENNReal
variable (hT : T.FiniteHorizon)

/-- Project normalized volume and integrate an observable
over the initial time interval of an orbit. -/
def vol (hT : T.FiniteHorizon) := (flowVolume T).map (project hT)
/-- Arc. -/
def arc (hT : T.FiniteHorizon) (f : Phase T → ℝ≥0∞) (x : X) (u : ℝ) :=
  ∫⁻ r in Ico 0 u, f (project hT (T.flow r x))

variable {f : Phase T → ℝ≥0∞}

/-- Arc periodic. -/
theorem arc_periodic (f : Phase T → ℝ≥0∞) (t : ℝ) (v : Fin 3 → ℤ) (x : X) :
    arc hT f (tshift v x) t = arc hT f x t := by
  simp only [arc,flow_tshift,project_shift]

/-- Arc meas. -/
theorem arc_meas (hf : Measurable f) (u : ℝ) : Measurable (fun x => arc hT f x u) :=
  (hf.comp ((project_meas hT).comp ((flow_meas T).comp
    (measurable_snd.prodMk measurable_fst)))).lintegral_prod_right'

/-- Arc roof meas. -/
theorem arc_roof_meas (hf : Measurable f) : Measurable (fun x => arc hT f x (T.tau1 x)) := by
  have h := ((hf.comp ((project_meas hT).comp ((flow_meas T).comp
    (measurable_snd.prodMk measurable_fst)))).indicator (strip_measurable T)).lintegral_prod_right'
    (ν := volume)
  unfold arc
  convert h using 1
  funext x
  rw [← lintegral_indicator measurableSet_Ico]
  rfl

/-- Volume arc. -/
theorem volume_arc (hf : Measurable f) :
    (∫⁻ p, f p ∂vol hT) = (ENNReal.ofReal (meanTime T))⁻¹ *
      ∫⁻ x, arc hT f x (T.tau1 x) ∂T.mu := by
  rw [vol,lintegral_map hf (project_meas hT)]
  erw [change_variables hT (hf.comp (project_meas hT))]
  congr 1
  apply lintegral_congr
  intro x
  rw [arc,Measure.restrict_congr_set Ioo_ae_eq_Ico]
  apply setLIntegral_congr_fun measurableSet_Ico
  intro r hr
  obtain ⟨v,hv⟩ := reduce_shift (flow0 r x)
  simp only [Function.comp_apply,flight,hv,project_shift,
    flow_eq_flow0 (show ¬ T.ColBy x r from fun h => hr.2.not_ge h.2)]

/-- Vol unit. -/
theorem vol_unit : vol hT univ = 1 := by
  have e := volume_arc hT (measurable_const (a := (1:ℝ≥0∞)))
  simp only [lintegral_const,one_mul,arc,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero] at e
  rw [e,← ofReal_integral_eq_lintegral_ofReal (mean_time hT).1 (ae_of_all _ T.tau1_nonneg)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mean_time hT).2).ne' ENNReal.ofReal_ne_top

/-- Vol full. -/
theorem vol_full : ∀ᵐ p ∂vol hT, p ∈ domain T := by
  rw [ae_iff]
  change vol hT (domain T)ᶜ = 0
  rw [← setLIntegral_one,← lintegral_indicator (domain_meas T).compl,
    volume_arc hT (measurable_const.indicator (domain_meas T).compl)]
  suffices h : (∫⁻ x, arc hT ((domain T)ᶜ.indicator fun _ => 1) x (T.tau1 x) ∂T.mu) = 0 by
    rw [h,mul_zero]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_mu] with x hx
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  exact indicator_of_notMem (notMem_compl_iff.mpr (project_mem hT
    (flow_mem_Omega (M_subset_Omega (MPos_subset_M hx)) hr.1))) _

end Flows.Billiards3D.Motion
