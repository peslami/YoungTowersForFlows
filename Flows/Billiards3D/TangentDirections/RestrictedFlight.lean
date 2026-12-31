import Flows.Billiards3D.TangentDirections.FlightRead
import Flows.Billiards3D.Tangencies.FluxEvent

/-! # Retaining the original set in a signed flight integral -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

def undoFlight (T : Table) (r : Bool) (j : ℕ) (x : X) :=
  T.starb (offset T) (readFlight T true j x) |> fun y =>
    if r then T.starb (offset T) y else y

theorem undo_meas (T : Table) (r : Bool) (j : ℕ) : Measurable (undoFlight T r j) := by
  have hm := (Table.measurable_starb (T := T) (offset T)).comp (read_meas T true j)
  cases r
  · exact hm
  · exact (Table.measurable_starb _).comp hm

theorem undo_eq (hT : T.FiniteHorizon) (w : Orbit T) (r : Bool) (j : ℕ) :
    undoFlight T r j (w.atSection 0) =
      flow0 (offset T) (if r then T.star (w.col (-(j:ℤ))) else w.col (-(j:ℤ))) := by
  unfold undoFlight
  rw [read_on_orbit hT,Orbit.shifted _ hT]
  simp only [orient,ite_true,Orbit.shift,add_zero,Orbit.rev,Table.starb_flow0,
    Table.star_star (Table.MPos_subset_M (w.outgoing _))]
  cases r <;> simp

theorem undo_read (hT : T.FiniteHorizon) (w : Orbit T) (r : Bool) (j : ℕ) :
    undoFlight T r j (readFlight T r j (w.atSection 0)) = w.atSection 0 := by
  rw [read_on_orbit hT,undo_eq hT,w.shifted hT]
  cases r <;> simp [orient,Orbit.shift,Orbit.rev,Table.star_star (Table.MPos_subset_M (w.outgoing _))]

theorem undo_translate (hT : T.FiniteHorizon) (w : Orbit T) (r : Bool) (j : ℕ) (v : Fin 3 → ℤ) :
    undoFlight T r j (tshift v (w.atSection 0)) = tshift v (undoFlight T r j (w.atSection 0)) := by
  have hw : tshift v (w.atSection 0) = (w.translate v).atSection 0 := by
    rw [w.shifted hT,Orbit.shifted _ hT,← Table.flow0_tshift]; rfl
  rw [hw,undo_eq hT,undo_eq hT,← Table.flow0_tshift]
  cases r
  · rfl
  · exact congrArg (flow0 _) (Table.star_tshift (Table.MPos_subset_M (w.outgoing _)))

theorem restrict_periodic (hT : T.FiniteHorizon) (r : Bool) (j : ℕ) (s : ℝ)
    {U : Set (X)} (hu : IsPeriodic U) :
    IsPeriodic (flightBad T s ∩ undoFlight T r j ⁻¹' U) := by
  intro v x
  rw [mem_inter_iff,mem_inter_iff,flightBad_periodic hT s v]
  refine and_congr_right fun hx => ?_
  obtain ⟨w,rfl,_⟩ := hx
  rw [mem_preimage,mem_preimage,undo_translate hT,hu]

/-- Change of origin for the *intersection* with a periodic family of boxes.
Only the genuine failed event is integrated at the new origin. -/
theorem read_intersection (hT : T.FiniteHorizon) (r : Bool) (j : ℕ) (s : ℝ)
    {U : Set (X)} (hm : MeasurableSet U) (hu : IsPeriodic U) :
    T.muFlat (offset T) (U ∩ readFlight T r j ⁻¹' flightBad T s) =
      T.muFlat (offset T) (flightBad T s ∩ undoFlight T r j ⁻¹' U) := by
  rw [← read_mass hT r j ((flightBad_meas hT s).inter (hm.preimage (undo_meas T r j)))
    (restrict_periodic hT r j s hu),Table.muFlat_eq (offset_separation hT) (offset_lt hT),
    Measure.map_apply (continuous_flow0 _).measurable
      (hm.inter ((flightBad_meas hT s).preimage (read_meas T r j))),
    Measure.map_apply (continuous_flow0 _).measurable
      (((flightBad_meas hT s).inter (hm.preimage (undo_meas T r j))).preimage (read_meas T r j))]
  apply measure_congr
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  simp only [mem_preimage,mem_inter_iff,← w.shifted hT,undo_read hT]
  exact and_comm

end Flows.Billiards3D.Section.Polygon
end
