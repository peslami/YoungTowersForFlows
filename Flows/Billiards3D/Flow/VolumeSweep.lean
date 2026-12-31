import Flows.Billiards3D.Flow.VolumeTiling

/-! # VolumeSweep -/

open Set Filter Topology MeasureTheory Metric Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume
local notation "Ω" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

/-- Integral over a single free flight. -/
def sweep (T : Table) (f : Ω → ℝ≥0∞) (x : Ω) :=
  ∫⁻ s in Ioo 0 (T.tau1 x), f (flow0 s x)

/-- Sweep meas. -/
theorem sweep_meas (T : Table) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (sweep T f) := by
  have hm : MeasurableSet {p : Ω × ℝ | p.2 ∈ Ioo 0 (T.tau1 p.1)} :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_tau1 (T := T)).comp measurable_fst))
  unfold sweep
  simp_rw [← lintegral_indicator measurableSet_Ioo]
  apply Measurable.lintegral_prod_right
  exact (hf.comp straight_meas).indicator hm

/-- Shift sweep. -/
theorem shift_sweep (T : Table) (a : Fin T.k × (Fin 3 → ℤ)) (y : Ω) (f : Ω → ℝ≥0∞) :
    sweep T f (T.exitO a y) =
    ∫⁻ t, (segment T a y).indicator (fun s => f (flow0 s y)) t := by
  unfold sweep
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_add_left_eq_self
    ((segment T a y).indicator (fun s => f (flow0 s y))) (leave T a y)]
  apply lintegral_congr
  intro t
  have he : leave T a y + t ∈ segment T a y ↔ t ∈ Ioo 0 (T.tau1 (T.exitO a y)) := by
    simp [segment]
  change (Ioo _ _).indicator _ t = _
  by_cases ht : t ∈ Ioo 0 (T.tau1 (T.exitO a y))
  · rw [indicator_of_mem ht,indicator_of_mem (he.mpr ht)]
    exact congrArg f (flow0_flow0 t (leave T a y) y)
  rw [indicator_of_notMem ht,indicator_of_notMem (mt he.mp ht)]

/-- Volume formula on the periodic lift. -/
theorem lifted_volume (hT : T.FiniteHorizon) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, sweep T f x ∂T.liftMeasure) = ∫⁻ x in free T, f x ∂Λ := by
  rw [liftMeasure,lintegral_sum_measure,← lintegral_indicator (free_meas T),
    ← lines (hf.indicator (free_meas T))]
  let F := fun (a : Fin T.k × (Fin 3 → ℤ)) =>
    (T.meetsO a).indicator (fun y => sweep T f (T.exitO a y))
  have hm (a) : Measurable (F a) :=
    ((sweep_meas T hf).comp measurable_exitAt).indicator measurableSet_meets
  have he (a : Fin T.k × (Fin 3 → ℤ)) :
      (∫⁻ x, sweep T f x ∂T.outO a) = ∫⁻ y, F a y ∂lineMeasure :=
    lintegral_exitAt (T.radius_pos a.1) (sweep_meas T hf)
  simp_rw [he]
  rw [← lintegral_tsum (fun a => (hm a).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_lineMeasure,no_walls T] with y hp hw
  let G := fun (a : Fin T.k × (Fin 3 → ℤ)) (t : ℝ) =>
    (T.meetsO a).indicator (fun z => (segment T a z).indicator (fun s => f (flow0 s z)) t) y
  have hg (a) : Measurable (G a) := by
    by_cases hy : y ∈ T.meetsO a
    · simp only [G,indicator_of_mem hy]
      exact (hf.comp (show Measurable (fun t => flow0 t y) by unfold flow0; fun_prop)).indicator
        measurableSet_Ioo
    simp only [G,indicator_of_notMem hy]
    exact measurable_const
  have he' (a) : F a y = ∫⁻ t, G a t := by
    by_cases hy : y ∈ T.meetsO a
    · simp only [F,G,indicator_of_mem hy,shift_sweep]
    simp [F,G,indicator_of_notMem hy]
  simp_rw [he']
  rw [← lintegral_tsum (fun a => (hg a).aemeasurable)]
  exact lintegral_congr_ae (hw.mono fun t ht => tile_sum hT hp ht f)

end Flows.Billiards3D.Volume
