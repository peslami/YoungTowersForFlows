import Flows.Billiards3D.Rectangles.SmallSlopeData
import Flows.Billiards3D.Rectangles.SmallCoordinate

/-! # SmallSideCalc -/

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

namespace SlopeData
variable {W : Window.Data T} {ref : Orbit T} {β b K : ℝ} {E : Set ℤ}
    (d : Control T) (hF : W.F = Window.frames ref) (hU : A.Q ⊆ W.source S)
    (hK : 3*(1+offset T) ≤ K) (h : A.SlopeData z I J β b r t)
    (hz : Angles W.F z) (hs : Angles.Size d z C) (hl : Angles.factor C ≤ K)
    (o : Coordinates)

include hU in
/-- Contact. -/
theorem contact (p : A.I × A.J) : (A.orbitAt p).point S 0 ∈ W.source S := by
  rw [orbit_point]
  exact hU (A.chart p).property

include hU hF in
/-- Subtract. -/
theorem subtract (p q : A.I × A.J) :
    let f := hz.affine W.horizon d hs hl o
    let U := W.chart S hK
    f.coord (U.coord (A.point q)) - f.coord (U.coord (A.point p)) =
      hz.matrix W.horizon d (Angles.chord W.F (A.orbitAt p) (A.orbitAt q)) := by
  have he := Window.Data.increment hF hK (contact hU p) (contact hU q)
  rw [orbit_point,orbit_point] at he
  dsimp only [Local.coord]
  rw [← map_sub,sub_sub_sub_cancel_right,he]
  rfl

include hU hF h in
/-- The angle and slope bounds on the product
give both side estimates with one common error. -/
theorem sides (h₀ : (0:ℤ) ∈ E)
    (ha : ∀ x ∈ I, ∀ y ∈ J, Agree z (A.orbitAt (x,y)) E) :
    let f := hz.affine W.horizon d hs hl o
    let U := W.chart S hK
    A.Sides z I J (fun p => f.coord (U.coord (A.point p)))
      ((1+C*(1+C))*(2*C*r^2 + t)) := by
  intro f U
  constructor
  · intro x hx x' hx' y hy
    have ht := hz.split_error W.horizon d hs (ha x hx y hy) (ha x' hx' y hy) h₀
      (h.position x hx y hy) (h.position x' hx' y hy)
      (h.velocity x hx y hy) (h.velocity x' hx' y hy) (h.past x hx x' hx' y hy)
    rw [Angles.model_unstable] at ht
    rw [subtract d hF hU hK hz hs hl o]
    exact ht
  · intro x hx y hy v hv
    have ht := hz.split_error W.horizon d hs (ha x hx y hy) (ha x hx v hv) h₀
      (h.position x hx y hy) (h.position x hx v hv)
      (h.velocity x hx y hy) (h.velocity x hx v hv) (h.future x hx y hy v hv)
    rw [Angles.model_stable] at ht
    rw [subtract d hF hU hK hz hs hl o]
    exact ht

end SlopeData

end Block

end Flows.Billiards3D.Section
