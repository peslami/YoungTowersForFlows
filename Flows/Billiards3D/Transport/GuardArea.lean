import Flows.Billiards3D.Transport.GuardInitial
import Flows.Billiards3D.Rotation.RotationDensity

/-! # Transfer to normalized area on the initial plane -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

/-- Normalized area of a measurable plane set.
The plane weight is pulled back by the chart inverse before integration. -/
theorem area_eq {D A : Set E2} {Y : E2 → E2}
    (hp : P.IsGenStdPair ℓ) (hy : ContinuousOn Y ℓ.D)
    (h : ∀ f : E2 → ℝ, (∫ y in ℓ.D, ℓ.ρ y * f (Y y)) = (∫ u in D, f u) / volume.real D)
    (ha : MeasurableSet A) :
    ENNReal.ofReal (volume.real (D ∩ A) / volume.real D) = ℓ.chartMeas (ℓ.D ∩ Y ⁻¹' A) := by
  classical
  have hm := hp.graph.measurableSet
  have hd : MeasurableSet (ℓ.D ∩ Y ⁻¹' A) := by
    have he : ℓ.D ∩ Y ⁻¹' A = ℓ.D ∩ (ℓ.D.piecewise Y (fun _ => 0)) ⁻¹' A := by
      ext u
      by_cases hu : u ∈ ℓ.D <;> simp [hu]
    rw [he]
    exact hm.inter (ha.preimage (hy.measurable_piecewise continuous_zero.continuousOn hm))
  rw [hp.chartMeas_eq hd inter_subset_left]
  have hi := h (A.indicator (fun _ => 1))
  rw [setIntegral_indicator ha,setIntegral_const,smul_eq_mul,mul_one] at hi
  rw [← hi,← inter_eq_right.mpr (show ℓ.D ∩ Y ⁻¹' A ⊆ ℓ.D from inter_subset_left),
    ← setIntegral_indicator hd]
  congr 1
  apply setIntegral_congr_fun hm
  intro u hu
  by_cases h' : Y u ∈ A <;> simp [hu,h']

end Flows.Billiards3D.Front.Guard
