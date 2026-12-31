import Flows.Billiards3D.Rectangles.SmallCenter

/-! # SmallCompute -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

namespace Data
variable (W : Data T) {z : Orbit T} (w : Orbit T)

/-- The local lift and the collision in the orbit
differ by a lattice translation. The radial vector is the
same in both lifts. -/
theorem collision (hF : W.F = frames z) (hp : w.point S 0 ∈ W.source S) :
    (w.radial 0 + W.F.o,w.v 0) ∈ W.F.cap ∧
    W.localCoord S (w.point S 0) = (W.F.q.project (w.radial 0),W.F.v.project (w.v 0)) := by
  obtain ⟨a,ha,he⟩ := onto_shift W.horizon S W.mem (w.on_section 0) hp
  have hb : flow0 (-(offset T)) (tshift a (w.atSection 0)) = tshift a (w.col 0) := by
    rw [w.shifted W.horizon,flow0_tshift,cancel]
  have hc := W.cover _ ha
  rw [hb] at hc
  have hu : ‖w.q 0 + lattice a - T.ctr (w.ball 0).1 ((w.ball 0).2+a)‖ =
      T.radius (w.ball 0).1 := by
    rw [Table.ctr_add_lattice,add_sub_add_right_eq_sub]
    exact w.sphere 0
  have hv := hc.2.1
  rw [hF] at hv
  have hd : ((w.ball 0).1,(w.ball 0).2+a) = z.ball 0 :=
    Table.obstacle_unique hu (show ‖w.q 0 + lattice a - T.ctr (z.ball 0).1 (z.ball 0).2‖ =
      T.radius (z.ball 0).1 from hv)
  have ho : W.F.o = T.ctr (w.ball 0).1 (w.ball 0).2 + lattice a := by
    rw [hF]
    change T.ctr (z.ball 0).1 (z.ball 0).2 = _
    rw [← hd]
    simp only [Table.ctr_add_lattice]
  have hx : tshift a (w.col 0) = (w.radial 0 + W.F.o,w.v 0) := by
    change (w.q 0 + lattice a,w.v 0) = _
    rw [ho,Orbit.radial,← add_assoc,sub_add_cancel]
  rw [hx] at hc
  refine ⟨hc,?_⟩
  rw [Orbit.point,← he,W.compute S ha,back,hb,hx,PairFrame.coord,add_sub_cancel_right]

end Data

end Flows.Billiards3D.Section.Window
