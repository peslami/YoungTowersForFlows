import Flows.Billiards3D.Rectangles.SmallSlopeApprox

/-! # SmallSides -/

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

/-- On every pair of sides of the product
of the projections, approximate the affine increment by
the image of the corresponding curvature graph. -/
structure Sides (A : Block S) (z : Orbit T) (I : Set A.I) (J : Set A.J)
    (B : A.I × A.J → Coordinates) (t : ℝ) : Prop where
  past : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J,
    ‖B (x',y) - B (x,y) -
      ((Angles.axis z).project (dq (A.orbitAt (x,y)) (A.orbitAt (x',y)) 0),0)‖ ≤ t
  future : ∀ x ∈ I, ∀ y ∈ J, ∀ v ∈ J,
    ‖B (x,v) - B (x,y) -
      (0,(Angles.axis z).project (Angles.gapVector z
        (dq (A.orbitAt (x,y)) (A.orbitAt (x,v)) 0)))‖ ≤ t

namespace Sides
variable (h : A.Sides z I J B t)
    {x x' x₀ : A.I} {y v y₀ : A.J}

include h in
/-- The opposite component varies by at most
the graph error. Fixing one reference point gives a function
of each coordinate separately. -/
theorem separate (hx : x ∈ I) (hy : y ∈ J) (ha : x₀ ∈ I) (hb : y₀ ∈ J) :
    dist (B (x,y)) ((B (x,y₀)).1,(B (x₀,y)).2) ≤ t := by
  have h₁ := (norm_fst_le _).trans (h.future x hx y₀ hb y hy)
  have h₂ := (norm_snd_le _).trans (h.past x₀ ha x hx y hy)
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] at h₁ h₂
  rw [dist_eq_norm]
  exact max_le h₁ h₂

/-- Transport. -/
theorem transport {a b c e u : Plane}
    (ha : ‖a - c‖ ≤ t) (hb : ‖b - e‖ ≤ t) (hu : ‖a-b-u‖ ≤ t) :
    ‖c-e-u‖ ≤ 3*t := by
  have h₁ := norm_sub_le (a-b-u) (a-c)
  have h₂ := norm_add_le (a-b-u-(a-c)) (b-e)
  rw [show a-b-u-(a-c)+(b-e) = c-e-u by abel] at h₂
  linarith only [ha,hb,hu,h₁,h₂]

include h
/-- Unstable. -/
theorem unstable (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hb : y₀ ∈ J) :
    ‖(B (x',y₀)).1 - (B (x,y₀)).1 -
      (Angles.axis z).project (dq (A.orbitAt (x,y)) (A.orbitAt (x',y)) 0)‖ ≤ 3*t := by
  have hf (a : A.I) (ha : a ∈ I) := h.separate ha hy hx hb
  simp only [Prod.dist_eq,max_le_iff] at hf
  simp only [dist_eq_norm] at hf
  exact transport (hf x' hx').1 (hf x hx).1
    ((norm_fst_le _).trans (h.past x hx x' hx' y hy))

/-- Stable. -/
theorem stable (hx : x ∈ I) (hy : y ∈ J) (hv : v ∈ J) (ha : x₀ ∈ I) :
    ‖(B (x₀,v)).2 - (B (x₀,y)).2 - (Angles.axis z).project (Angles.gapVector z
      (dq (A.orbitAt (x,y)) (A.orbitAt (x,v)) 0))‖ ≤ 3*t := by
  have hf (b : A.J) (hb : b ∈ J) := h.separate hx hb ha hy
  simp only [Prod.dist_eq,max_le_iff] at hf
  simp only [dist_eq_norm] at hf
  exact transport (hf v hv).2 (hf y hy).2
    ((norm_snd_le _).trans (h.future x hx y hy v hv))

end Sides

end Block

end Flows.Billiards3D.Section
