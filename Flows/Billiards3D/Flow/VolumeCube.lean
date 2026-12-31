import Flows.Billiards3D.Flow.VolumeSweep

/-! # VolumeCube -/

open Set Filter Topology MeasureTheory Metric Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume
local notation "Ω" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

/-- Half-open cell in the periodic lift. -/
def cube := {x : Ω | ∀ i, 0 ≤ x.1 i ∧ x.1 i < 1}

/-- Cube meas. -/
theorem cube_meas : MeasurableSet cube := by
  unfold cube
  simp only [ofPred_forall]
  have hm (i : Fin 3) : Measurable (fun x : Ω => x.1 i) := by fun_prop
  exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const (hm i)).inter
    (measurableSet_lt (hm i) measurable_const)

/-- Cube sum. -/
theorem cube_sum (f : Ω → ℝ≥0∞) (x : Ω) :
    (∑' v, cube.indicator f (tshift v x)) = f (reduce x) := by
  obtain ⟨v,hv⟩ := reduce_shift x
  have hc : tshift v x ∈ cube := by
    rw [← hv]
    exact fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  rw [tsum_eq_single v,indicator_of_mem hc,hv]
  intro w hw
  apply indicator_of_notMem
  intro he
  apply hw
  funext i
  have h (u) (hu : tshift u x ∈ cube) : ⌊x.1 i⌋ + u i = 0 := by
    rw [← Int.floor_add_intCast,Int.floor_eq_iff]
    simp only [Int.cast_zero,zero_add]
    exact hu i
  exact add_left_cancel ((h w he).trans (h v hc).symm)

/-- Sweep sum. -/
theorem sweep_sum (T : Table) {f : Ω → ℝ≥0∞} (hf : Measurable f) (x : Ω) :
    (∑' v, sweep T (cube.indicator f) (tshift v x)) = sweep T (f ∘ reduce) x := by
  have hm (v) : Measurable (fun s => cube.indicator f (tshift v (flow0 s x))) :=
    (hf.indicator cube_meas).comp ((show Measurable (tshift v) by unfold tshift; fun_prop).comp
      (show Measurable (fun s => flow0 s x) by unfold flow0; fun_prop))
  simp only [sweep,Table.tau1_tshift,flow0_tshift]
  rw [← lintegral_tsum (fun v => (hm v).aemeasurable)]
  exact lintegral_congr fun s => cube_sum f _

/-- Unnormalized change of variables on the torus. -/
theorem cell_integral (hT : T.FiniteHorizon) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, sweep T (f ∘ reduce) x ∂T.cellMeasure) =
      ∫⁻ y, f y ∂((volume.restrict (freeCell T)).prod area) := by
  have hi := lifted_volume hT (hf.indicator cube_meas)
  rw [liftMeasure,lintegral_sum_measure,tsum_prod',lintegral_indicator cube_meas,
    Measure.restrict_restrict cube_meas] at hi
  have he : cube ∩ free T = freeCell T ×ˢ (univ : Set E3) := by
    ext y
    simp [cube,free,freeCell]
  rw [he,← Measure.prod_restrict,Measure.restrict_univ] at hi
  rw [← hi,cellMeasure,lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  have hm := sweep_meas T (hf.indicator cube_meas)
  have ht (v) : Measurable (fun y => sweep T (cube.indicator f) (tshift v y)) :=
    hm.comp (show Measurable (tshift v) by unfold tshift; fun_prop)
  simp_rw [← sweep_sum T hf]
  rw [lintegral_tsum (fun v => (ht v).aemeasurable)]
  refine tsum_congr fun v => ?_
  simpa using lintegral_tshift_out hm i 0 v

end Flows.Billiards3D.Volume
