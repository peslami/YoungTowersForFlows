import Flows.Billiards3D.Landing.FrontLate

/-! # Real integrals over timed descendants -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {ℓ : StdPair} {G : Coll} {s : G.ι → ℝ}

/-- The original measure as a sum of pullbacks. -/
theorem Spread.measure (h : Spread T ℓ G s) :
    ℓ.meas = Measure.sum (fun i => ENNReal.ofReal (G.p i) •
      (G.pair i).meas.map (act T (-s i))) := by
  ext S hS
  have he := h (S.indicator (1 : E3 × E3 → ℝ≥0∞)) (measurable_const.indicator hS)
  rw [Measure.sum_apply _ hS,← lintegral_indicator_one hS,← he]
  apply tsum_congr
  intro i
  rw [smul_apply,Measure.map_apply (measurable_act _ _) hS,smul_eq_mul,
    ← lintegral_indicator_one (hS.preimage (measurable_act T (-s i)))]
  rfl

/-- Summation with elapsed times.
Almost everywhere measurability on the original front suffices. -/
theorem Spread.integral (h : Spread T ℓ G s) {f : E3 × E3 → ℝ} (hf : Integrable f ℓ.meas) :
    HasSum (fun i => G.p i * ∫ x, f (act T (-s i) x) ∂(G.pair i).meas)
      (∫ x, f x ∂ℓ.meas) := by
  rw [h.measure] at hf ⊢
  refine (hasSum_integral_measure hf).congr_fun (fun i => ?_)
  have hi := hf.mono_measure (show ENNReal.ofReal (G.p i) •
      (G.pair i).meas.map (act T (-s i)) ≤ _ from by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.sum_apply _ hS]
    exact le_tsum (fun j => (ENNReal.ofReal (G.p j) •
      (G.pair j).meas.map (act T (-s j))) S) i)
  have hp := G.p_pos i
  have hm := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal hp.le,smul_eq_mul,
    integral_map (measurable_act _ _).aemeasurable hm.aestronglyMeasurable]

end Flows.Billiards3D.Front
