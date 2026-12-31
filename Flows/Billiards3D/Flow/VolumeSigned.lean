import Flows.Billiards3D.Flow.VolumeJacobian

/-! # VolumeSigned -/

open Set MeasureTheory Billiard3D Billiard3D.Table
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Volume

local notation "Ω" => E3 × E3
variable {T : Table}

/-- Elapsed time from the previous collision, including zero
and excluding the next collision. -/
def strip (T : Table) : Set (Ω × ℝ) := {p | p.2 ∈ Ico 0 (T.tau1 p.1)}

/-- Strip measurable. -/
theorem strip_measurable (T : Table) : MeasurableSet (strip T) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_tau1.comp measurable_fst))

/-- Section finite. -/
theorem section_finite (hT : T.FiniteHorizon) : IsFiniteMeasure T.mu := by
  constructor
  rw [mu,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (cell_ne_zero hT) cell_lt_top.ne]
  exact ENNReal.one_lt_top

/-- The half-open representation changes only one endpoint
per flight. The product measure restricted to the strip has total mass
equal to the mean flight time. -/
theorem preserving (hT : T.FiniteHorizon) :
    MeasurePreserving (Function.uncurry flight) ((T.mu.prod volume).restrict (strip T))
      (ENNReal.ofReal (meanTime T) • flowVolume T) := by
  have := section_finite hT
  refine ⟨measurable_flight,?_⟩
  ext A hA
  let k := A.indicator (fun _ => (1:ℝ≥0∞))
  have hk : Measurable k := measurable_const.indicator hA
  have hInd (ν : Measure Ω) : (∫⁻ x, k x ∂ν) = ν A := by
    unfold k
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul]
  have he := change_variables hT hk
  rw [hInd] at he
  rw [smul_apply,smul_eq_mul,he, ENNReal.mul_inv_cancel_left
    (ENNReal.ofReal_pos.mpr (mean_time hT).2).ne' ENNReal.ofReal_ne_top]
  erw [← hInd,
    lintegral_map hk measurable_flight,← lintegral_indicator (strip_measurable T),
    lintegral_prod _ ((hk.comp measurable_flight).indicator (strip_measurable T)).aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ s, (Ico 0 (T.tau1 x)).indicator (fun s => k (flight x s)) s) = _
  rw [lintegral_indicator measurableSet_Ico, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]


/-- Pull back an integrable test to the half-open free flights. -/
theorem flight_integrable (hT : T.FiniteHorizon) {f : Ω → ℝ} (hf : Integrable f (flowVolume T)) :
    Integrable ((strip T).indicator (fun z => f (Function.uncurry flight z))) (T.mu.prod volume) :=
  (integrable_indicator_iff (strip_measurable T)).mpr
    ((preserving hT).integrable_comp_of_integrable (hf.smul_measure ENNReal.ofReal_ne_top))

/-- Signed change of variables. The mean time is the integral
of the flight time against the normalized collision measure. -/
theorem integral_flight (hT : T.FiniteHorizon) {f : Ω → ℝ} (hf : Integrable f (flowVolume T)) :
    (∫ x, f x ∂flowVolume T) = (meanTime T)⁻¹ *
      ∫ x, ∫ s in Ico 0 (T.tau1 x), f (flight x s) ∂volume ∂T.mu := by
  have := section_finite hT
  have hp := preserving hT
  have hm := (mean_time hT).2
  have he := integral_map hp.measurable.aemeasurable (f := f)
    (by rw [hp.map_eq]; exact (hf.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable)
  erw [hp.map_eq,integral_smul_measure,ENNReal.toReal_ofReal hm.le,smul_eq_mul,
    ← integral_indicator (strip_measurable T),integral_prod _ (flight_integrable hT hf)] at he
  rw [← inv_mul_cancel_left₀ hm.ne' (∫ x, f x ∂flowVolume T),he]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_indicator measurableSet_Ico]
  rfl

end Flows.Billiards3D.Volume
