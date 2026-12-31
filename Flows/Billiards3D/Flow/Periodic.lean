import Flows.Billiards3D.Flow.Phase
import Flows.Billiards3D.Exchange.Projection

/-! # The shifted section on the periodic table -/

open Set Billiard3D MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Motion

/-- Periodic projection to collision and flight states. -/
def periodic {T : Table} (hT : T.FiniteHorizon) : Section.Projection T (Phase T) where
  project := project hT
  borel := project_meas hT
  range := project_image hT
  metric := project_dist hT

end Flows.Billiards3D.Motion
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]

/-- Image of the section at the fixed offset. -/
def surface (S : Projection T M) := S.project '' T.Sigma (offset T)

/-- Projected section measure. -/
def flat (S : Projection T M) := (T.muFlat (offset T)).map S.project

/-- Regular points of the shifted section. -/
def regular (S : Projection T M) := {p | ∃ w : Orbit T, w.point S 0 = p}

/-- Every regular point lies in the shifted section. -/
theorem regular_subset (S : Projection T M) : regular S ⊆ surface S := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨hp,i,z,hz,hs⟩ := w.outgoing 0
  exact ⟨_,⟨w.col 0,⟨hp,i,z,hz,hs.le⟩,rfl⟩,rfl⟩

/-- One lift of a regular section point.
The integer indexing is relative to the last reflection. -/
def orbit (S : Projection T M) (z : regular S) : Orbit T := Classical.choose z.property

/-- Orbit zero. -/
theorem orbit_zero (S : Projection T M) (z : regular S) : (orbit S z).point S 0 = z.val :=
  Classical.choose_spec z.property

/-- Mass of the projected section measure. -/
theorem flat_one (hT : T.FiniteHorizon) (S : Projection T M) : flat S univ = 1 := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  rw [flat,Measure.map_apply S.borel MeasurableSet.univ,preimage_univ,measure_univ]

end Flows.Billiards3D.Section
