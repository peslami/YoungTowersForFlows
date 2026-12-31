import Flows.Billiards3D.Flow.Phase

/-! # Descend -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


open Volume
local notation "X" => E3 × E3

/-- Use the outgoing convention on the quotient. -/
def domain (T : Table) := {p : Phase T | lift p ∈ T.Omega}
/-- Evolve. -/
def evolve (hT : T.FiniteHorizon) (t : ℝ) (p : Phase T) :=
  project hT (act T t (lift p))

/-- Domain meas. -/
theorem domain_meas (T : Table) : MeasurableSet (domain T) :=
  lift_meas T (omega_meas T)

variable (hT : T.FiniteHorizon)
/-- Evolve meas. -/
theorem evolve_meas : Measurable (Function.uncurry (evolve hT)) :=
  (project_meas hT).comp ((act_meas T).comp
    (measurable_fst.prodMk ((lift_meas T).comp measurable_snd)))

/-- In domain. -/
theorem in_domain (hx : x ∈ physical T) : project hT x ∈ domain T ↔ x ∈ T.Omega := by
  change rep (project hT x).val ∈ T.Omega ↔ _
  rw [project_val hT hx,omega_rep]

/-- Project mem. -/
theorem project_mem (hx : x ∈ T.Omega) : project hT x ∈ domain T :=
  (in_domain hT (physical_omega hx)).mpr hx

/-- Evolve maps. -/
theorem evolve_maps (t : ℝ) : MapsTo (evolve hT t) (domain T) (domain T) :=
  fun p hp => project_mem hT (maps (x := lift p) hp t)

/-- Evolve project. -/
theorem evolve_project (hx : x ∈ physical T) (t : ℝ) :
    evolve hT t (project hT x) = project hT (act T t x) := by
  obtain ⟨v,hv⟩ := reduce_shift x
  rw [evolve,lift,project_val hT hx,rep_proj,hv,act_shift,project_shift]

/-- Evolve nonneg. -/
theorem evolve_nonneg (hx : x ∈ physical T) (ht : 0 ≤ t) :
    evolve hT t (project hT x) = project hT (T.flow t x) := by
  rw [evolve_project hT hx,positive T ht]

/-- Evolve zero. -/
theorem evolve_zero (p : Phase T) : evolve hT 0 p = p := by
  rw [evolve,positive T le_rfl,T.flow_zero,project_lift]

/-- Evolve add. -/
theorem evolve_add (s t : ℝ) {p : Phase T} (hp : p ∈ domain T) :
    evolve hT s (evolve hT t p) = evolve hT (s+t) p := by
  have hx : lift p ∈ T.Omega := hp
  exact (evolve_project hT (physical_omega (maps hx t)) s).trans
    (congrArg (project hT) (add hT hx s t))

end Flows.Billiards3D.Motion
