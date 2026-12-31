import Flows.Billiards3D.Visits.VisitModulus
import Flows.Billiards3D.Rectangles.LateTests
import Flows.Billiards3D.Rectangles.Spacing
import Flows.Billiards3D.Rectangles.Clauses

/-! # Coordinates of the small rectangles and the full target -/

open MeasureTheory Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}

/-- Plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
/-- Coordinates. -/
abbrev Coordinates := Plane × Plane

/-- A fixed chart of the shifted section.
Both metric comparisons refer to the section itself. -/
structure Chart (S : Projection T M) (K : ℝ) where
  domain : Set M
  target : Set Coordinates
  source_open : IsOpen domain
  target_open : IsOpen target
  coord : M → Coordinates
  bijection : BijOn coord (domain ∩ surface S) target
  bound : ∀ p ∈ domain ∩ surface S, ∀ q ∈ domain ∩ surface S,
    dist (coord p) (coord q) ≤ K * dist p q ∧ dist p q ≤ K * dist (coord p) (coord q)

/-- Cubes and local affine coordinates.
The lower corner and side in the fixed chart specify the cube. -/
def cube (p : Coordinates) (e : ℝ) : Set Coordinates :=
  {q | ∀ i, q.1 i ∈ Icc (p.1 i) (p.1 i + e) ∧ q.2 i ∈ Icc (p.2 i) (p.2 i + e)}

/-- Local. -/
structure Local (K : ℝ) where
  linear : Coordinates ≃ₗ[ℝ] Coordinates
  origin : Coordinates
  upper : ∀ p, ‖linear p‖ ≤ K * ‖p‖
  lower : ∀ p, ‖p‖ ≤ K * ‖linear p‖

/-- Coord. -/
def Local.coord {K : ℝ} (f : Local K) (p : Coordinates) := f.linear (p - f.origin)

namespace Block

variable (A : Block S)

/-- Displacement in the section coordinates of Q7.
The circuit estimate and coordinate estimates use the whole product of
the projections. The density comparison is pointwise. -/
def SmallCube (H : A.I × A.J → ℝ) {K : ℝ} (U : Chart S K) (κ e : ℝ) (p : Coordinates) : Prop :=
  let B := {z | U.coord (A.point z) ∈ cube p e}
  let I := Prod.fst '' B
  let J := Prod.snd '' B
  ∃ (f : Local K) (X : A.I → Plane) (Y : A.J → Plane)
    (H₁ : A.I → ℝ) (H₂ : A.J → ℝ),
    (∃ y ∈ J, ∀ x, X x = (f.coord (U.coord (A.point (x,y)))).1) ∧
    (∃ x ∈ I, ∀ y, Y y = (f.coord (U.coord (A.point (x,y)))).2) ∧
    (∀ x ∈ I, ∀ y ∈ J, A.point (x,y) ∈ U.domain ∧
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ K * e^(1+κ)) ∧
    (∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ v ∈ J,
      |A.circuit x x' y v + inner ℝ (X x' - X x) (Y v - Y y)| ≤ K * e^(2+κ)) ∧
    Measurable H₁ ∧ Measurable H₂ ∧
    (∀ x ∈ I, K⁻¹ ≤ H₁ x ∧ H₁ x ≤ K) ∧ (∀ y ∈ J, K⁻¹ ≤ H₂ y ∧ H₂ y ≤ K) ∧
    ∀ z ∈ I ×ˢ J,
      |H z / (H₁ z.1 * H₂ z.2) - 1| ≤ K * e^κ

/-- Q7. The chart and neighborhood precede the size.
The exception controls the membership test and selects the cubes. -/
def Q7 (H : A.I × A.J → ℝ) (κ a₀ K C : ℝ) : Prop :=
  ∃ U : Chart S K, A.Q ⊆ U.domain ∧ ∀ b ≥ C, ∃ e₀ > (0:ℝ), ∀ e : ℝ, 0 < e → e < e₀ →
    ∃ E : Set M, MeasurableSet E ∧ flat S E ≤ ENNReal.ofReal (C * e^a₀) ∧
      (∀ z ∈ regular S ∩ U.domain, ∀ z' ∈ regular S ∩ U.domain, z ∉ E → z' ∉ E →
        dist z z' ≤ b*e → (z ∈ A.Q ↔ z' ∈ A.Q)) ∧
      ∀ p, (∃ z ∈ A.Q \ E, U.coord z ∈ cube p e) →
        A.SmallCube H U κ e p

end Block

/-- Simultaneous rectangles. The contraction rate, contraction bound and all
constants of Q7 precede the spacing. The chart and its scale threshold
are chosen for the given block. -/
def Rectangles (S : Projection T M) (ψ : Framework.BorelFlow M) : Prop :=
  0 < offset T ∧ flat S univ = 1 ∧
    ∃ lam K κ a₀ C₇ : ℝ, 0 < lam ∧ 1 ≤ K ∧ 0 < κ ∧ 0 < a₀ ∧ 1 ≤ C₇ ∧ ∀ k₀ : ℕ,
      ∃ (A : Block S) (H : A.I × A.J → ℝ) (lamQ a c₅ c C : ℝ),
        0 < lamQ ∧ 0 < a ∧ 0 < c₅ ∧ 0 < c ∧ 1 ≤ C ∧
        A.Q1 H C ∧ A.Q2 lam K ∧ A.Spaced k₀ ∧ A.Q4 a lamQ C ∧
        A.Q5 lam c₅ C ∧ A.Q6 H lam C ∧ A.Q7 H κ a₀ K C₇ ∧ A.Q8 ψ c C

end Flows.Billiards3D.Section
