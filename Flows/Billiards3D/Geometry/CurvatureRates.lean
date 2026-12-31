import Flows.Billiards3D.Geometry.Incidence
import Flows.Billiards3D.Rotation.Rotation

/-! # Constants for the curvature estimates -/

open Billiard3D
namespace Flows.Billiards3D.Section

/-- For Lemma 19.4. Uniform curvature estimates under finite horizon.
The incidence bound is uniform over all regular orbits. -/
theorem curvature_rates {T : Table} (hT : T.FiniteHorizon) :
    ∃ (d : Control T) (C : ℝ), Curvature.Estimates d C :=
  Curvature.estimates hT (Orbit.incidence hT)

end Flows.Billiards3D.Section
