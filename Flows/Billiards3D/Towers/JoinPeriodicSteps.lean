import Flows.Billiards3D.Towers.JoinCommon
import Flows.Billiards3D.Exchange.Back

/-! # The two first returns on the periodic section -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section
open Motion

variable {T : Table} (hT : T.FiniteHorizon)

/-- Forward and backward steps on the periodic section.
Each preserves the projected flat measure. -/
def periodicSteps : Steps (periodic hT) where
  next := nextPoint hT
  prev := previous hT
  next_mass := ⟨nextPoint_meas hT, Measure.ext (fun _ he =>
    (Measure.map_apply (nextPoint_meas hT) he).trans (flat_nextPoint hT he))⟩
  prev_mass := ⟨previous_meas hT, Measure.ext (fun _ he =>
    (Measure.map_apply (previous_meas hT) he).trans (flat_previous hT he))⟩
  along := return_orbit hT

/-- Measurable flight lengths at every integer index.
The measurable representative changes the collision only by a lattice translation. -/
theorem periodic_lengths (A : Block (periodic hT)) (j : ℤ) :
    Measurable (fun p => (A.orbitAt p).length j) := by
  have hm : Measurable (fun p => (A.orbitAt p).point (periodic hT) j) := by
    by_cases hj : 0 ≤ j
    · have e : (fun p => (A.orbitAt p).point (periodic hT) j) =
          (nextPoint hT)^[j.toNat] ∘ A.point := by
        funext p
        exact ((A.from_point (periodicSteps hT) p j.toNat).trans
          (by rw [Int.toNat_of_nonneg hj])).symm
      rw [e]
      exact ((nextPoint_meas hT).iterate _).comp A.embedded.measurable
    have e : (fun p => (A.orbitAt p).point (periodic hT) j) =
        (previous hT)^[(-j).toNat] ∘ A.point := by
      funext p
      exact ((A.to_point (periodicSteps hT) p (-j).toNat).trans
        (by rw [show -(((-j).toNat):ℤ) = j by omega])).symm
    rw [e]
    exact ((previous_meas hT).iterate _).comp A.embedded.measurable
  have he : (fun p => (A.orbitAt p).length j) =
      (fun p => T.tau1 (collisionAt ((A.orbitAt p).point (periodic hT) j))) := by
    funext p
    obtain ⟨v,hv⟩ := recover hT (A.orbitAt p) j
    rw [hv,Table.tau1_tshift]
    rfl
  rw [he]
  exact Table.measurable_tau1.comp (collision_meas.comp hm)

end Flows.Billiards3D.Section
