import Flows.Billiards3D.Rectangles.SmallSides
import Flows.Billiards3D.Rectangles.Circuit

/-! # SmallLiftSides -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Block
variable {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M} {A : Block S}
    {I : Set A.I} {J : Set A.J} {B : A.I × A.J → Coordinates}
    {z : Orbit T} {r t : ℝ}

namespace Sides
variable (h : A.Sides z I J B t) {x x' x₀ : A.I} {y v y₀ : A.J}

/-- Lift difference. -/
theorem lift_difference (F : Frame) {p : Plane} {u : E3}
    (hu : F.lift (F.project u) = u) (hp : ‖p - F.project u‖ ≤ t) :
    ‖F.lift p - u‖ ≤ t := by
  rw [← hu,← map_sub,Frame.lift_norm]
  exact hp

include h

/-- Lift first. -/
theorem lift_first (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hb : y₀ ∈ J) :
    ‖(Angles.axis z).lift ((B (x',y₀)).1 - (B (x,y₀)).1) -
      transverse (z.v 0) (dq (A.orbitAt (x,y)) (A.orbitAt (x',y)) 0)‖ ≤ 3*t := by
  have hu := h.unstable hx hx' hy hb
  rw [← (Angles.axis z).lift_norm,map_sub,Frame.lift_project] at hu
  exact hu

/-- Lift second. -/
theorem lift_second (d : Control T) (hx : x ∈ I) (hy : y ∈ J) (hv : v ∈ J) (ha : x₀ ∈ I) :
    ‖(Angles.axis z).lift ((B (x₀,v)).2 - (B (x₀,y)).2) -
      Angles.gapVector z (dq (A.orbitAt (x,y)) (A.orbitAt (x,v)) 0)‖ ≤ 3*t :=
  lift_difference _ (Angles.lift_gap (d := d) _) (h.stable hx hy hv ha)

/-- The second coordinate difference on the
reference unstable coordinate is controlled by the position
chord and the error of the graph approximation. -/
theorem lift_size (d : Control T) (hs : Angles.Size d z C)
    (hy : y ∈ J) (hv : v ∈ J) (ha : x₀ ∈ I)
    (hq : ‖dq (A.orbitAt (x₀,y)) (A.orbitAt (x₀,v)) 0‖ ≤ r) :
    ‖(Angles.axis z).lift ((B (x₀,v)).2 - (B (x₀,y)).2)‖ ≤ 3*t + 2*C*r := by
  have ht := h.lift_second d ha hy hv ha
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ht ?_)
  have hp := hs.two
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul ?_ ((transverse.norm_le _ (z.v_unit 0)).trans hq)
      (norm_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add hs.unstable_le hs.stable_le).trans_eq
    (by ring))

end Sides

end Block

end Flows.Billiards3D.Section
