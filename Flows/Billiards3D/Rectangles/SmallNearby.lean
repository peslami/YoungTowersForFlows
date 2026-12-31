import Flows.Billiards3D.Rectangles.SmallReach

/-! # SmallNearby -/

open Billiard3D Real Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {β a K D e C lam : ℝ}

namespace Block
variable {P : ℝ} {I : Set A.I} {J : Set A.J} {z : A.I × A.J}

/-- Uniform section radius and bounds for
the full chords on the product of the projections. -/
structure Nearby (A : Block S) (z : A.I × A.J) (I : Set A.I) (J : Set A.J)
    (r : ℝ) : Prop where
  section_dist : ∀ x ∈ I, ∀ y ∈ J, dist (A.point z) (A.point (x,y)) ≤ r
  position : ∀ x ∈ I, ∀ y ∈ J, ‖dq (A.orbitAt z) (A.orbitAt (x,y)) 0‖ ≤ r
  velocity : ∀ x ∈ I, ∀ y ∈ J, ‖dv (A.orbitAt z) (A.orbitAt (x,y)) 0‖ ≤ r
  chord : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ v ∈ J,
    ‖dq (A.orbitAt (x,y)) (A.orbitAt (x',v)) 0‖ ≤ r

/-- Turn the section radius into the chord
bounds by the two lower estimates for the quotient metric. -/
theorem nearby {R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hP : 1 ≤ P)
    (hq : ∀ w u : Orbit T, ‖dq w u 0‖ ≤ P * dist (w.point S 0) (u.point S 0))
    (hv : ∀ w u : Orbit T, ‖dv w u 0‖ ≤ dist (w.point S 0) (u.point S 0))
    (h : ∀ x ∈ I, ∀ y ∈ J, dist (A.point z) (A.point (x,y)) ≤ R*e) :
    A.Nearby z I J (2*P*R*e) := by
  have hp := zero_lt_one.trans_le hP
  have hb : R*e ≤ 2*P*R*e := by
    rw [mul_assoc (2*P)]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hP])
  refine ⟨fun x hx y hy => (h x hx y hy).trans hb,?_,?_,?_⟩
  · intro x hx y hy
    have hu := hq (A.orbitAt z) (A.orbitAt (x,y))
    rw [orbit_point,orbit_point] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_left (h x hx y hy) hp.le).trans ?_)
    rw [mul_assoc (2*P),mul_assoc 2]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro x hx y hy
    have hu := hv (A.orbitAt z) (A.orbitAt (x,y))
    rw [orbit_point,orbit_point] at hu
    exact hu.trans ((h x hx y hy).trans hb)
  intro x hx x' hx' y hy v hv'
  have hu := hq (A.orbitAt (x,y)) (A.orbitAt (x',v))
  rw [orbit_point,orbit_point] at hu
  have hw := h x hx y hy
  rw [dist_comm] at hw
  have ht := (dist_triangle _ (A.point z) _).trans (add_le_add hw (h x' hx' v hv'))
  exact hu.trans ((mul_le_mul_of_nonneg_left ht hp.le).trans_eq (by ring))

end Block

end Flows.Billiards3D.Section
