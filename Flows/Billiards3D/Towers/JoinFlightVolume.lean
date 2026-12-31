import Flows.Billiards3D.Towers.JoinFlightIntegral

/-! # Recover phase volume by integrating through one flight -/

open Set MeasureTheory Filter Billiard3D
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Volume

variable {T : Table} (hT : T.FiniteHorizon) {f : Phase T → ℝ≥0∞}

/-- Translating the fixed offset from the section to the observable. -/
theorem flightIntegral_arc (f : Phase T → ℝ≥0∞) (w : Orbit T) :
    flightIntegral hT f (readPoint hT (w.col 0)) =
      arc hT (f ∘ evolve hT (offset T)) (w.col 0) (T.tau1 (w.col 0)) := by
  rw [read_orbit,flightIntegral_orbit]
  change (∫⁻ s in Ico 0 (T.tau1 (w.col 0)), f (evolve hT s
    (project hT (T.flow (offset T) (w.col 0))))) = _
  unfold arc
  apply setLIntegral_congr_fun measurableSet_Ico
  intro s hs
  have hp := w.outgoing_omega 0
  dsimp only [Function.comp_apply]
  rw [← evolve_nonneg hT (physical_omega hp) (offset_pos hT).le,
    ← evolve_nonneg hT (physical_omega hp) hs.1,
    evolve_add hT _ _ (project_mem hT hp),evolve_add hT _ _ (project_mem hT hp),add_comm]

/-- The flight integral with respect to the flat measure.
The factor is the mean time between collisions for normalized collision measure. -/
theorem flightIntegral_volume (hf : Measurable f) :
    (∫⁻ x, flightIntegral hT f x ∂flat (periodic hT)) =
      ENNReal.ofReal (meanTime T) * (∫⁻ p, f p ∂vol hT) := by
  let g := f ∘ evolve hT (offset T)
  have hg : Measurable g := hf.comp (fixed_meas hT _)
  have hv : (∫⁻ p, f p ∂vol hT) = (∫⁻ p, g p ∂vol hT) :=
    ((preserves hT (offset T)).lintegral_comp hf).symm
  rw [← (read_preserves hT).lintegral_comp (flightIntegral_meas hT hf),
    hv,volume_arc hT hg,← mul_assoc,ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (mean_time hT).2).ne' ENNReal.ofReal_ne_top,one_mul]
  apply lintegral_congr_ae
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  exact flightIntegral_arc hT f w

end Flows.Billiards3D.Section
