import Flows.Billiards3D.Rectangles.SmallCover
import Flows.Billiards3D.Rectangles.SmallQuadratic

/-! # SmallCoordinate -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Window.Data
variable {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {W : Data T} {z w u : Orbit T} {K : ℝ}

/-- Subtracting values in the fixed section chart
gives the projected radial and velocity chords, regardless
of the representatives used for the two orbits. -/
theorem increment (hF : W.F = frames z) (hK : 3*(1+offset T) ≤ K)
    (hw : w.point S 0 ∈ W.source S) (hu : u.point S 0 ∈ W.source S) :
    (W.chart S hK).coord (u.point S 0) - (W.chart S hK).coord (w.point S 0) =
      Angles.chord W.F w u := by
  change W.localCoord S _ - W.localCoord S _ = _
  rw [(W.collision u hF hu).2,(W.collision w hF hw).2]
  simp only [Angles.chord,dq,dv,map_sub,Prod.mk_sub_mk]

/-- Angles. -/
theorem angles (hF : W.F = frames z) (hw : w.point S 0 ∈ W.source S) :
    Angles W.F w := Angles.of_cap (W.collision w hF hw).1

end Window.Data

end Flows.Billiards3D.Section
