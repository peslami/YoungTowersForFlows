import Flows.Billiards3D.Towers.JoinSweep
import Flows.Billiards3D.Towers.JoinCollisionClock
import Flows.Billiards3D.Towers.JoinPeriodicSteps

/-! # A single flight on the shifted periodic section -/

open Set MeasureTheory Filter Billiard3D
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion

variable {T : Table} (hT : T.FiniteHorizon) {f : Phase T → ℝ≥0∞}

/-- Flight integral starting at the periodic section.
Read the flight length at the collision preceding the fixed section offset. -/
def flightIntegral (f : Phase T → ℝ≥0∞) (x : Phase T) :=
  sweep hT f x (T.tau1 (collisionAt x))

/-- Measurable flight integral. -/
theorem flightIntegral_meas (hf : Measurable f) : Measurable (flightIntegral hT f) :=
  sweep_meas hT hf measurable_id (Table.measurable_tau1.comp collision_meas)

/-- The collision representative gives the original length. -/
theorem flightIntegral_orbit (f : Phase T → ℝ≥0∞) (w : Orbit T) (j : ℤ) :
    flightIntegral hT f (w.point (periodic hT) j) =
      sweep hT f (w.point (periodic hT) j) (w.length j) := by
  obtain ⟨v,hv⟩ := recover hT w j
  rw [flightIntegral,hv,Table.tau1_tshift]
  rfl

/-- The section measure in collision coordinates. -/
theorem read_preserves : MeasurePreserving (readPoint hT) T.mu (flat (periodic hT)) :=
  ⟨read_meas hT,Measure.ext (fun _ he =>
    (Measure.map_apply (read_meas hT) he).trans (flat_apply hT he).symm)⟩

/-- A uniform bound outside a null set. -/
theorem flightIntegral_bound (D : Control T) (hm : Measurable f) (hf : ∀ p, f p ≤ 1) :
    ∀ᵐ x ∂flat (periodic hT), flightIntegral hT f x ≤ ENNReal.ofReal D.L := by
  rw [← (read_preserves hT).map_eq]
  apply (ae_map_iff (read_meas hT).aemeasurable
    (measurableSet_le (flightIntegral_meas hT hm) measurable_const)).mpr
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  rw [read_orbit,flightIntegral_orbit]
  exact (sweep_bound hT hf _ _).trans (ENNReal.ofReal_le_ofReal (D.upper w _))

/-- Splitting at the intermediate section times. -/
theorem Block.sweep_elapsed (A : Block (periodic hT)) (hf : Measurable f)
    (p : A.I × A.J) (n : ℕ) :
    sweep hT f (A.point p) ((A.orbitAt p).elapsed n) =
      ∑ i ∈ Finset.range n, flightIntegral hT f ((nextPoint hT)^[i] (A.point p)) := by
  induction n with
  | zero => simp [Orbit.elapsed,sweep]
  | succ n ih =>
    have he := (A.orbitAt p).section_evolve hT n
    rw [A.orbit_point] at he
    rw [Orbit.elapsed_succ,sweep_add hT hf (A.point_domain p)
      ((A.orbitAt p).elapsed_nonneg n) ((A.orbitAt p).length_pos n).le,ih,
      Finset.sum_range_succ,he]
    have hm : (nextPoint hT)^[n] (A.point p) = (A.orbitAt p).point (periodic hT) n :=
      A.from_point (periodicSteps hT) p n
    rw [hm,flightIntegral_orbit]

end Flows.Billiards3D.Section
