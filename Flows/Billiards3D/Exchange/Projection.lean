import Billiard3D.Setting.BilliardMeasure
import Flows.Billiards3D.Geometry.Offset

/-! # The quotient distance on the section -/

open Set Billiard3D
noncomputable section
namespace Flows.Billiards3D.Section

/-- Projection to the periodic table.
The distance between projected states is the infimum over
all lattice translates of the second lift. -/
structure Projection (T : Table) (M : Type) [MetricSpace M] [MeasurableSpace M] where
  project : E3 × E3 → M
  borel : Measurable project
  range : project '' (T.config ×ˢ Metric.sphere (0 : E3) 1) = univ
  metric : ∀ x ∈ T.config ×ˢ Metric.sphere (0 : E3) 1,
    ∀ y ∈ T.config ×ˢ Metric.sphere (0 : E3) 1,
      dist (project x) (project y) = ⨅ v, dist x (tshift v y)

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]

/-- Projected orbit on the shifted section. -/
def Orbit.point (w : Orbit T) (S : Projection T M) (i : ℤ) := S.project (w.atSection i)

end Flows.Billiards3D.Section
