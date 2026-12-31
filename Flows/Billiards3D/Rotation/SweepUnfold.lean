import Flows.Billiards3D.Rotation.SweepPeriodic
import Flows.Billiards3D.Flow.FlowVolume

/-! # Unfolding the lifted density over the physical cell -/

open Billiard3D Billiard3D.Table MeasureTheory Set
open Flows.Billiards3D.Motion Flows.Billiards3D.Volume
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
local notation "X" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

/-- Translation invariance of lifted product volume. -/
theorem integral_shift (v : Fin 3 → ℤ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (tshift v x) ∂Λ) = ∫⁻ x, f x ∂Λ := by
  rw [lintegral_prod_symm (fun x => f (tshift v x)) (hf.comp (show Measurable (tshift v) by unfold tshift; fun_prop)).aemeasurable,
    lintegral_prod_symm f hf.aemeasurable]
  exact lintegral_congr fun p => lintegral_add_right_eq_self (fun q => f (q,p)) (lattice v)

/-- Integral of one translate on the lifted cube. -/
theorem integral_translate (v : Fin 3 → ℤ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in cube, f (tshift v x) ∂Λ) =
      ∫⁻ x, cube.indicator (fun _ => (1:ℝ≥0∞)) (tshift (-v) x) * f x ∂Λ := by
  have h : Measurable (fun x => cube.indicator (fun _ => (1:ℝ≥0∞)) (tshift (-v) x) * f x) :=
    ((measurable_const.indicator cube_meas).comp
      (show Measurable (tshift (-v)) by unfold tshift; fun_prop)).mul hf
  rw [← lintegral_indicator cube_meas,← integral_shift v h]
  apply lintegral_congr
  intro x
  simp only [shifts_add,add_neg_cancel]
  rw [show tshift 0 x = x by simp [tshift,lattice_zero]]
  by_cases hx : x ∈ cube <;> simp [hx]

/-- Unfolding the whole cell. -/
theorem unfold_cell {f : X → ℝ≥0∞} (hf : Measurable f) (hs : ∀ x, f x ≠ 0 → x ∈ free T) :
    (∫⁻ x, ∑' v, f (tshift v x) ∂((volume.restrict (freeCell T)).prod area)) =
      ∫⁻ x, f x ∂Λ := by
  have he : cube ∩ free T = freeCell T ×ˢ (univ : Set E3) := by
    ext x
    simp [cube,free,freeCell]
  have hm (v) : Measurable (fun x => f (tshift v x)) :=
    hf.comp (show Measurable (tshift v) by unfold tshift; fun_prop)
  rw [← Measure.restrict_univ (μ := area),Measure.prod_restrict,Measure.restrict_univ,← he,inter_comm,
    ← Measure.restrict_restrict (free_meas T),← lintegral_indicator (free_meas T)]
  trans ∫⁻ x in cube, ∑' v, f (tshift v x) ∂Λ
  · apply lintegral_congr
    intro x
    by_cases hx : x ∈ free T
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    have hz : ∀ v, f (tshift v x) = 0 := fun v => by
      by_contra h
      exact hs _ h (T.scatterers_add_lattice (not_not.mp hx) v)
    simp [hz]
  rw [lintegral_tsum (fun v => (hm v).aemeasurable)]
  simp_rw [integral_translate _ hf]
  rw [← lintegral_tsum (f := fun v x => cube.indicator (fun _ => (1:ℝ≥0∞)) (tshift (-v) x) * f x)
    (fun v => (((measurable_const.indicator cube_meas).comp
    (show Measurable (tshift (-v)) by unfold tshift; fun_prop)).mul hf).aemeasurable)]
  apply lintegral_congr
  intro x
  erw [ENNReal.tsum_mul_right,(Equiv.neg _).tsum_eq
    (fun v => cube.indicator (fun _ => (1:ℝ≥0∞)) (tshift v x)),cube_sum,one_mul]

end Flows.Billiards3D.Front.Rotation
