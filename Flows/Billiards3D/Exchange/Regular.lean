import Flows.Billiards3D.Endpoints.Clean
import Flows.Billiards3D.Flow.Periodic

/-! # Regular -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion
variable (hT : T.FiniteHorizon)

/-- Recover the collision by moving back along the initial
free segment from the chosen representative of the section state. -/
theorem regular_iff (p : Phase T) :
    p ∈ regular (periodic hT) ↔ flow0 (-(offset T)) (lift p) ∈ clearBoth T := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := Volume.reduce_shift (w.atSection 0)
    change flow0 _ (rep (project hT (w.atSection 0)).val) ∈ _
    rw [project_val hT (w.in_model hT 0),rep_proj,hv,flow0_tshift,clear_shift,
      w.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero']
    exact orbit_clear w
  intro hp
  obtain ⟨w,hw⟩ := (clear_iff hT _).mp hp
  refine ⟨w,?_⟩
  change project hT (w.atSection 0) = p
  rw [w.shifted hT,hw,flow0_flow0,neg_add_cancel,flow0_zero',project_lift]

/-- Regular meas. -/
theorem regular_meas : MeasurableSet (regular (periodic hT)) := by
  rw [show regular (periodic hT) =
    (fun p => flow0 (-(offset T)) (lift p)) ⁻¹' clearBoth T from Set.ext (regular_iff hT)]
  exact (clear_meas hT).preimage
    ((show Measurable (flow0 (-(offset T))) by unfold flow0; fun_prop).comp (lift_meas T))

/-- The regular section has full measure under the image
of the normalized collision measure. -/
theorem regular_full : ∀ᵐ p ∂flat (periodic hT), p ∈ regular (periodic hT) := by
  have hm : Measurable (T.flow (offset T)) :=
    (flow_meas T).comp (measurable_const.prodMk measurable_id)
  rw [flat,muFlat,Measure.map_map (periodic hT).borel hm]
  refine (ae_map_iff ((periodic hT).borel.comp hm).aemeasurable (regular_meas hT)).mpr ?_
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  exact ⟨w,rfl⟩

end Flows.Billiards3D.Section
