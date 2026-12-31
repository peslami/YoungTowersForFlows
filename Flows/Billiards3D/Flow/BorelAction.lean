import Flows.Billiards3D.Flow.Descend
import Flows.Billiards3D.Flow.Periodic
import ErgodicTheory.Suspension.Invariance

/-! # The Borel action on the periodic table

The action agrees with the lifted motion on all outgoing
states. The remaining boundary representatives are fixed.
-/

open Set Billiard3D MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Motion
variable {T : Table} (hT : T.FiniteHorizon)

/-- Motion on the whole phase space.
The invariant domain uses the outgoing convention at collisions. -/
def flow : Framework.BorelFlow (Phase T) := by
  classical
  exact {
    act := fun t p => if p ∈ domain T then evolve hT t p else p
    measurable := (evolve_meas hT).ite (measurable_snd (domain_meas T)) measurable_snd
    zero := fun p => by simp [evolve_zero]
    add := fun s t p => by
      by_cases hp : p ∈ domain T
      · simp only [ite_eq_left hp,ite_eq_left (evolve_maps hT t hp),evolve_add hT s t hp]
      simp only [ite_eq_right hp]
  }

/-- Agreement on the invariant domain. -/
theorem flow_eq (t : ℝ) {p : Phase T} (hp : p ∈ domain T) :
    (flow hT).act t p = evolve hT t p := by
  simp [flow,hp]

/-- Projected action at every real time. -/
theorem flow_lift (t : ℝ) {x : E3 × E3} (hx : x ∈ T.Omega) :
    (flow hT).act t (project hT x) = project hT (act T t x) := by
  rw [flow_eq hT t (project_mem hT hx),evolve_project hT (physical_omega hx)]

/-- Forward motion from the shifted section. -/
theorem flow_section {t : ℝ} (ht : 0 ≤ t) (w : Section.Orbit T) (i : ℤ) :
    (flow hT).act t (w.point (periodic hT) i) =
      project hT (T.flow t (w.atSection i)) := by
  have ho := Table.sigma_subset_Omega (Section.offset_pos hT).le (w.on_section i)
  exact (flow_lift hT t ho).trans (congrArg (project hT) (positive T ht _))

end Flows.Billiards3D.Motion
