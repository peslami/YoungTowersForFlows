module

public import Flows.Anosov.Plante.CircuitLocal

/-! # Two routes from a reference point -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Circulation.Form
variable (ω : Form) (a b h x x' y v : ℝ)

/-- Unstable origin coordinate.
Take the stable side before the unstable side. -/
def unstableOrigin := h - (∫ t in b..y, ω.Q a t) - (∫ t in a..x, ω.P t y)
/-- Stable origin coordinate.
Take the unstable side before the stable side. -/
def stableOrigin := h - (∫ t in a..x, ω.P t b) - (∫ t in b..y, ω.Q x t)
/-- Reference circuit time.
Use the rectangle from the reference coordinates to the prescribed point. -/
def D := ω.time a x b y
/-- Stable displacement.
Subtract the two reference circuit times at fixed unstable coordinate. -/
def shift := ω.D a b x v - ω.D a b x y

/-- Difference of origins.
Combine the four side integrals with the circuit orientation. -/
theorem difference :
    ω.stableOrigin a b h x y = ω.unstableOrigin a b h x y + ω.D a b x y := by
  unfold stableOrigin unstableOrigin D time
  ring

variable {ω a b h x x' y v} {I J : Set ℝ}

/-- Change of the unstable origin.
Use addition of horizontal integrals. -/
theorem Regular.unstable (hr : ω.Regular I J) (ha : a ∈ I) (hx : x ∈ I)
    (hx' : x' ∈ I) (hy : y ∈ J) :
    ω.unstableOrigin a b h x' y - ω.unstableOrigin a b h x y =
      -(∫ t in x..x', ω.P t y) := by
  unfold unstableOrigin
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hr.horizontal a ha x hx y hy) (hr.horizontal x hx x' hx' y hy)]
  ring

/-- Change of the stable origin.
Use addition of vertical integrals. -/
theorem Regular.stable (hr : ω.Regular I J) (hb : b ∈ J) (hx : x ∈ I)
    (hy : y ∈ J) (hv : v ∈ J) :
    ω.stableOrigin a b h x v - ω.stableOrigin a b h x y =
      -(∫ t in y..v, ω.Q x t) := by
  unfold stableOrigin
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hr.vertical x hx b hb y hy) (hr.vertical x hx y hy v hv)]
  ring

/-- Stable displacement formula.
Split the reference circuit in the stable coordinate. -/
theorem Regular.shift (hr : ω.Regular I J) (ha : a ∈ I) (hb : b ∈ J)
    (hx : x ∈ I) (hy : y ∈ J) (hv : v ∈ J) :
    ω.shift a b x y v = ω.time a x y v := by
  unfold Form.shift D
  rw [ω.split_y a x b v y (hr.vertical a ha b hb y hy) (hr.vertical a ha y hy v hv)
    (hr.vertical x hx b hb y hy) (hr.vertical x hx y hy v hv)]
  ring

/-- Temporal displacement identity.
Split in the unstable coordinate after subtracting the stable displacements. -/
theorem Regular.TD (hr : ω.Regular I J) (ha : a ∈ I) (hb : b ∈ J)
    (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hv : v ∈ J) :
    ω.time x x' y v = ω.shift a b x' y v - ω.shift a b x y v := by
  rw [hr.shift ha hb hx' hy hv,hr.shift ha hb hx hy hv,
    ω.split_x a x' y v x (hr.horizontal a ha x hx y hy) (hr.horizontal x hx x' hx' y hy)
      (hr.horizontal a ha x hx v hv) (hr.horizontal x hx x' hx' v hv)]
  ring

end Flows.Anosov.Circulation.Form
