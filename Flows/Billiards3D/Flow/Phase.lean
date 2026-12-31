import Flows.Billiards3D.Flow.Quotient
import Flows.Billiards3D.Flow.Borel

/-! # Phase -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


open Volume
local notation "X" => E3 × E3

/-- Closed table times the unit sphere. -/
def physical (T : Table) : Set X := T.config ×ˢ Metric.sphere (0 : E3) 1
/-- Phase. -/
abbrev Phase (T : Table) := {p : Ambient // rep p ∈ physical T}

/-- Physical meas. -/
theorem physical_meas (T : Table) : MeasurableSet (physical T) :=
  isOpen_interior.isClosed_compl.measurableSet.prod (Metric.isClosed_sphere.measurableSet)

/-- Physical shift. -/
theorem physical_shift {v : Fin 3 → ℤ} : tshift v x ∈ physical T ↔ x ∈ physical T :=
  and_congr config_shift Iff.rfl

/-- Physical omega. -/
theorem physical_omega (hx : x ∈ T.Omega) : x ∈ physical T :=
  ⟨hx.1,by rw [Metric.mem_sphere,dist_zero_right]; exact hx.2.1⟩

/-- Physical rep. -/
theorem physical_rep : rep (proj x) ∈ physical T ↔ x ∈ physical T := by
  obtain ⟨v,h⟩ := reduce_shift x
  rw [rep_proj,h,physical_shift]

/-- Omega rep. -/
theorem omega_rep : rep (proj x) ∈ T.Omega ↔ x ∈ T.Omega := by
  obtain ⟨v,h⟩ := reduce_shift x
  rw [rep_proj,h,omega_shift]

/-- Nonempty. -/
theorem nonempty (hT : T.FiniteHorizon) : Nonempty (Phase T) := by
  have := isProbabilityMeasure_mu hT
  obtain ⟨z,hz⟩ := (ae_mu (T := T)).exists
  exact ⟨⟨proj z,physical_rep.mpr (physical_omega (M_subset_Omega (MPos_subset_M hz)))⟩⟩

variable (hT : T.FiniteHorizon)

open Classical in
/-- The total projection uses a fixed value off the physical set. -/
def project (hT : T.FiniteHorizon) (x : X) : Phase T :=
  if h : x ∈ physical T then ⟨proj x,physical_rep.mpr h⟩ else Classical.choice (nonempty hT)

/-- Project val. -/
theorem project_val (hx : x ∈ physical T) : (project hT x).val = proj x := by
  rw [project,dite_eq_left hx]

/-- Project meas. -/
theorem project_meas : Measurable (project hT) := by
  classical
  let e : Ambient := (Classical.choice (nonempty hT)).val
  have h : Measurable (fun x => (project hT x).val) := by
    have eq : (fun x => (project hT x).val) = (physical T).piecewise proj (fun _ => e) := by
      funext z
      by_cases hz : z ∈ physical T <;> simp [project, hz, piecewise, e]
    rw [eq]
    exact proj_meas.piecewise (physical_meas T) measurable_const
  exact h.subtype_mk

/-- Project shift. -/
theorem project_shift (v : Fin 3 → ℤ) (x : X) : project hT (tshift v x) = project hT x := by
  by_cases h : x ∈ physical T
  · exact Subtype.ext (by rw [project_val hT (physical_shift.mpr h),project_val hT h,proj_shift])
  rw [project, dite_eq_right (mt physical_shift.mp h),project,dite_eq_right h]

/-- Project dist. -/
theorem project_dist (x : X) (hx : x ∈ physical T) (y : X) (hy : y ∈ physical T) :
    dist (project hT x) (project hT y) = ⨅ v, dist x (tshift v y) := by
  rw [Subtype.dist_eq, project_val hT hx, project_val hT hy,proj_dist]

/-- Lift. -/
def lift (p : Phase T) : X := rep p.val

/-- Lift meas. -/
theorem lift_meas (T : Table) : Measurable (lift (T := T)) := rep_meas.comp measurable_subtype_coe

/-- Project lift. -/
theorem project_lift (p : Phase T) : project hT (lift p) = p :=
  Subtype.ext ((project_val hT p.property).trans (proj_rep p.val))

/-- Project image. -/
theorem project_image : project hT '' (physical T) = univ :=
  eq_univ_of_forall fun p => ⟨lift p,p.property,project_lift hT p⟩

end Flows.Billiards3D.Motion
