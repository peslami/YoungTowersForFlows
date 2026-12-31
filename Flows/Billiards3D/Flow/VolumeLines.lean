import Flows.Billiards3D.Flow.VolumeRay

/-! # VolumeLines -/

open Set Filter Topology MeasureTheory Metric Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume
local notation "Ω" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

/-- Straight meas. -/
theorem straight_meas : Measurable (fun p : Ω × ℝ => flow0 p.2 p.1) := by
  unfold flow0
  fun_prop

/-- Straight integral. -/
theorem straight_integral {f : Ω → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, f (flow0 t x) ∂Λ) = ∫⁻ x, f x ∂Λ := by
  rw [lintegral_prod_symm (fun y => f (flow0 t y)) (hf.comp (continuous_flow0 t).measurable).aemeasurable,
    lintegral_prod_symm _ hf.aemeasurable]
  exact lintegral_congr fun p => lintegral_add_right_eq_self (fun q => f (q,p)) (t • p)

/-- Slab time. -/
theorem slab_time {x : Ω} (hp : ‖x.2‖ = 1) (c : ℝ≥0∞) :
    (∫⁻ t : ℝ, lineSlab.indicator (fun _ => c) (flow0 (-t) x)) = c := by
  let a := ⟪x.2,x.1⟫
  have he (t : ℝ) : flow0 (-t) x ∈ lineSlab ↔ t ∈ Ioo (a-1/2) (a+1/2) := by
    change |⟪x.2,x.1 + -t • x.2⟫| < 1/2 ↔ _
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp,abs_lt,mem_Ioo]
    unfold a
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have hh (t : ℝ) : lineSlab.indicator (fun _ => c) (flow0 (-t) x) =
      (Ioo (a-1/2) (a+1/2)).indicator (fun _ => c) t := by simp [indicator,he]
  simp_rw [hh]
  rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,Real.volume_Ioo,
    show a+1/2-(a-1/2) = 1 by ring,ENNReal.ofReal_one,mul_one]

/-- Straightening the line slab, whose length is one. -/
theorem lines {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ∫⁻ t : ℝ, f (flow0 t y) ∂volume ∂lineMeasure) = ∫⁻ x, f x ∂Λ := by
  have : SFinite lineMeasure := by unfold lineMeasure; infer_instance
  have he (t : ℝ) : (∫⁻ y, f (flow0 t y) ∂lineMeasure) =
      ∫⁻ x, lineSlab.indicator (fun _ => f x) (flow0 (-t) x) ∂Λ := by
    rw [lineMeasure,← lintegral_indicator measurableSet_lineSlab,
      ← straight_integral (f := lineSlab.indicator (fun y => f (flow0 t y))) ((hf.comp (continuous_flow0 t).measurable).indicator
        measurableSet_lineSlab) (-t)]
    simp only [indicator,flow0_flow0,neg_add_cancel,flow0_zero']
  rw [lintegral_lintegral_swap (f := fun y t => f (flow0 t y)) (hf.comp straight_meas).aemeasurable]
  simp_rw [he]
  have hm : Measurable (fun p : ℝ × Ω =>
      lineSlab.indicator (fun _ => f p.2) (flow0 (-p.1) p.2)) := by
    let S := (fun p : ℝ × Ω => flow0 (-p.1) p.2) ⁻¹' lineSlab
    have hs : MeasurableSet S := (show Measurable (fun p : ℝ × Ω => flow0 (-p.1) p.2) by
      unfold flow0; fun_prop) measurableSet_lineSlab
    have heq : (fun p : ℝ × Ω => lineSlab.indicator (fun _ => f p.2) (flow0 (-p.1) p.2)) =
        S.indicator (f ∘ Prod.snd) := by
      funext p
      by_cases h : flow0 (-p.1) p.2 ∈ lineSlab
      · rw [indicator_of_mem h,indicator_of_mem (show p ∈ S from h)]; rfl
      · rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ S from h)]
    rw [heq]
    exact (hf.comp measurable_snd).indicator hs
  rw [lintegral_lintegral_swap (f := fun t x =>
    lineSlab.indicator (fun _ => f x) (flow0 (-t) x)) hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_area] with x hx
  exact slab_time hx _

end Flows.Billiards3D.Volume
