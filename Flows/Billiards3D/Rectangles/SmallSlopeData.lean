import Flows.Billiards3D.Rectangles.SmallLiftSides

/-! # SmallSlopeData -/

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

/-- Estimates for the orbits over the product
of the projections. The position and velocity chord bounds
are kept separate from the slope error. -/
structure SlopeData (A : Block S) (z : Orbit T) (I : Set A.I) (J : Set A.J)
    (β b r t : ℝ) : Prop where
  slow : ∀ x ∈ I, ∀ y ∈ J, Slow (A.orbitAt (x,y)) β b
  position : ∀ x ∈ I, ∀ y ∈ J, ‖dq z (A.orbitAt (x,y)) 0‖ ≤ r
  velocity : ∀ x ∈ I, ∀ y ∈ J, ‖dv z (A.orbitAt (x,y)) 0‖ ≤ r
  chord : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ v ∈ J,
    ‖dq (A.orbitAt (x,y)) (A.orbitAt (x',v)) 0‖ ≤ r
  past : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J,
    let P := A.orbitAt (x,y)
    let Q := A.orbitAt (x',y)
    ‖dv P Q 0 - unstable z 0 (transverse (z.v 0) (dq P Q 0))‖ ≤ t
  future : ∀ x ∈ I, ∀ y ∈ J, ∀ v ∈ J,
    let P := A.orbitAt (x,y)
    let Q := A.orbitAt (x,v)
    ‖dv P Q 0 - stable z 0 (transverse (z.v 0) (dq P Q 0))‖ ≤ t

namespace SlopeData
variable {β b s : ℝ} (h : A.SlopeData z I J β b r t)
    (hs : A.Sides z I J B s) {x x' x₀ : A.I} {y v y₀ : A.J}
open Circuit
include h hs

/-- The same coordinate differences fit both
opposite sides, with three times the graph error. -/
theorem first {R E : ℝ} (hr : r ≤ R) (ht : t ≤ E) (he : 3*s ≤ E)
    (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hb : y₀ ∈ J) :
    UnstableSide z (A.orbitAt (x,y)) (A.orbitAt (x',y))
      ((Angles.axis z).lift ((B (x',y₀)).1 - (B (x,y₀)).1)) R E :=
  ⟨(h.chord x hx x' hx' y hy y hy).trans hr,(h.past x hx x' hx' y hy).trans ht,
    (hs.lift_first hx hx' hy hb).trans he⟩

/-- Second. -/
theorem second (d : Control T) {R E : ℝ} (hr : r ≤ R) (ht : t ≤ E) (he : 3*s ≤ E)
    (hx : x ∈ I) (hy : y ∈ J) (hv : v ∈ J) (ha : x₀ ∈ I) :
    StableSide z (A.orbitAt (x,y)) (A.orbitAt (x,v))
      ((Angles.axis z).lift ((B (x₀,v)).2 - (B (x₀,y)).2)) R E :=
  ⟨(h.chord x hx x hx y hy v hv).trans hr,(h.future x hx y hy v hv).trans ht,
    (hs.lift_second d hx hy hv ha).trans he⟩

end SlopeData

end Block

end Flows.Billiards3D.Section
