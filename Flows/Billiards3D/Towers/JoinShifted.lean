import Flows.Billiards3D.Towers.JoinTransport

/-! # Independence of the two shifted return times -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {L γ : ℝ} {k n : ℕ} (R : Steps S)

/-- Times between the shifted origins of a return segment.
The common translation of the unstable origins is retained at each endpoint. -/
def stableGap (v : A.J) (p q : A.I × A.J) (n : ℕ) :=
  (A.orbitAt p).elapsed n + A.a q.1 v q.2 - A.a p.1 v p.2

/-- Unstable gap. -/
def unstableGap (u : A.I) (U : ℝ) (p q : A.I × A.J) (n : ℕ) :=
  (A.orbitAt p).elapsed n + (A.b q.2 u q.1 - U) - (A.b p.2 u p.1 - U)

/-- Independence of the departing past. -/
theorem stableGap_eq (hT : T.FiniteHorizon) (h₂ : A.Q2 γ L) (v : A.J)
    {x x' : A.I} {y a y' a' : A.J}
    (h : A.point (x',y') = (A.orbitAt (x,y)).point S n)
    (h' : A.point (x',a') = (A.orbitAt (x,a)).point S n) :
    A.stableGap v (x,y) (x',y') n = A.stableGap v (x,a) (x',a') n := by
  have he := (Orbit.transport hT ((A.orbit_point _).trans h)
    ((A.orbit_point _).trans h')).1 (h₂.1 x y a).1
  change A.a x y a =
    (A.orbitAt (x,a)).elapsed n - (A.orbitAt (x,y)).elapsed n + A.a x' y' a' at he
  unfold stableGap
  dsimp only
  linarith only [he,a_sub h₂ x v y a,a_sub h₂ x' v y' a']

/-- Independence of the arriving future. -/
theorem unstableGap_eq (hT : T.FiniteHorizon) (h₂ : A.Q2 γ L) (u : A.I) (U : ℝ)
    {y y' : A.J} {x a x' a' : A.I}
    (h : A.point (x',y') = (A.orbitAt (x,y)).point S n)
    (h' : A.point (a',y') = (A.orbitAt (a,y)).point S n) :
    A.unstableGap u U (x,y) (x',y') n = A.unstableGap u U (a,y) (a',y') n := by
  have he := (Orbit.transport hT ((A.orbit_point _).trans h)
    ((A.orbit_point _).trans h')).2 (h₂.2 y' x' a').1
  change A.b y x a =
    (A.orbitAt (a,y)).elapsed n - (A.orbitAt (x,y)).elapsed n + A.b y' x' a' at he
  unfold unstableGap
  dsimp only
  linarith only [he,b_sub h₂ y u x a U,b_sub h₂ y' u x' a' U]

/-- Next return. -/
theorem next_return (p : A.I × A.J) :
    A.point (A.revisit R.next p) = (A.orbitAt p).point S (A.hit R.next p) := by
  rw [A.point_revisit,Visit.induced,A.from_point]
  rfl

/-- Previous return. -/
theorem previous_return (p : A.I × A.J) :
    A.point (A.revisit R.prev p) = (A.orbitAt p).point S (-(A.hit R.prev p:ℤ)) := by
  rw [A.point_revisit,Visit.induced,A.to_point]
  rfl

/-- Return forward. -/
theorem return_forward {p : A.I × A.J} (hp : 1 ≤ A.hit R.prev p) :
    A.point p = (A.orbitAt (A.revisit R.prev p)).point S (A.hit R.prev p) := by
  obtain ⟨hh,hq⟩ := A.revisit_inv R.prev_maps R.next_prev hp
  simpa only [hh,hq] using A.next_return R (A.revisit R.prev p)

end Flows.Billiards3D.Section.Block
