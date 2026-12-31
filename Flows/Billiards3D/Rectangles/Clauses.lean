import Flows.Billiards3D.Flow.Periodic

/-! # The collision rectangle before induction to a flow rectangle -/

open MeasureTheory Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}

/-- Borel coordinates on a positive set of regular section points. -/
structure Block (S : Projection T M) where
  Q : Set M
  measurable : MeasurableSet Q
  positive : 0 < flat S Q
  inside : Q ⊆ regular S
  I : Type
  J : Type
  [spaceI : MeasurableSpace I]
  [spaceJ : MeasurableSpace J]
  chart : I × J ≃ᵐ Q

attribute [instance] Block.spaceI Block.spaceJ

namespace Block

variable (A : Block S)

/-- Point, lifted orbit and normalized section measure in coordinates. -/
def point (p : A.I × A.J) : M := (A.chart p).val

/-- Orbit at. -/
def orbitAt (p : A.I × A.J) : Orbit T :=
  orbit S ⟨A.point p,A.inside (A.chart p).property⟩

/-- Mass. -/
def mass : Measure (A.I × A.J) :=
  (flat S A.Q)⁻¹ • (flat S).comap A.point

/-- First. -/
def first : Measure A.I := A.mass.map Prod.fst

/-- Second. -/
def second : Measure A.J := A.mass.map Prod.snd

/-- Q1. The full forward and backward itineraries
include the ball of index zero. The two measures are the marginals. -/
def Q1 (H : A.I × A.J → ℝ) (C : ℝ) : Prop :=
  (∀ x y v, Agree (A.orbitAt (x,y)) (A.orbitAt (x,v)) (Ici 0)) ∧
  (∀ y x x', Agree (A.orbitAt (x,y)) (A.orbitAt (x',y)) (Iic 0)) ∧
  A.first univ = 1 ∧ A.second univ = 1 ∧ Measurable H ∧
  (∀ p, C⁻¹ ≤ H p ∧ H p ≤ C) ∧
  A.mass = (A.first.prod A.second).withDensity (fun p => ENNReal.ofReal (H p)) ∧
  (∀ x, (∫ y, H (x,y) ∂A.second) = 1) ∧ (∀ y, (∫ x, H (x,y) ∂A.first) = 1)

/-- Q2. Both alignment times are computed from the
actual flights. The prefactor and decay rate precede the return cutoff. -/
def Q2 (lam C : ℝ) : Prop :=
  (∀ x y v, let w := A.orbitAt (x,y)
            let w' := A.orbitAt (x,v)
            Summable (fun i : ℕ => diff w w' i) ∧
              ∀ n : ℕ, dist (w.point S n) (w'.point S n) + |forward w w' n| ≤
                C * exp (-lam*n) * dist (A.point (x,y)) (A.point (x,v))) ∧
  (∀ y x x', let w := A.orbitAt (x,y)
             let w' := A.orbitAt (x',y)
             Summable (fun i : ℕ => diff w w' (-(i:ℤ)-1)) ∧
               ∀ n : ℕ, dist (w.point S (-(n:ℤ))) (w'.point S (-(n:ℤ))) + |backward w w' n| ≤
                 C * exp (-lam*n) * dist (A.point (x,y)) (A.point (x',y)))

/-- Q3. The same coordinate at a return is
quantified once for both returned points. -/
def Q3 : Prop :=
  (∀ y x x' (n : ℕ), 1 ≤ n →
    let p := (A.orbitAt (x,y)).point S (-(n:ℤ))
    let p' := (A.orbitAt (x',y)).point S (-(n:ℤ))
    p ∈ A.Q → ∃ v l l', A.point (l,v) = p ∧ A.point (l',v) = p') ∧
  (∀ x y y' (n : ℕ), 1 ≤ n →
    let p := (A.orbitAt (x,y)).point S n
    let p' := (A.orbitAt (x,y')).point S n
    p ∈ A.Q → ∃ u v v', A.point (u,v) = p ∧ A.point (u,v') = p')

/-- Q4. Count visits among the original section
iterates, projecting the points only when testing membership. -/
def Q4 (a lamQ C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → T.muFlat (offset T)
    {z | (∑ i ∈ Finset.range n, A.Q.indicator (fun _ => (1:ℝ))
      (S.project ((T.Fb (offset T))^[i] z))) < a*n} ≤ ENNReal.ofReal (C * exp (-lamQ*n))

/-- Q5. The metric tests compare with every nearby
regular state, even if that state is exceptional. -/
def Q5 (lam c₅ C : ℝ) : Prop :=
  ∀ n : ℕ,
    (∀ z z' : regular S, Agree (orbit S z) (orbit S z') (Icc (-(n:ℤ)) n) →
      dist z.val z'.val ≤ C * exp (-lam*n)) ∧
    ∃ E : Set M, MeasurableSet E ∧ flat S E ≤ ENNReal.ofReal (C * exp (-lam*n)) ∧
      (∀ z z' : regular S, z.val ∉ E → z'.val ∉ E →
        Agree (orbit S z) (orbit S z') (Icc (-(n:ℤ)) n) → (z.val ∈ A.Q ↔ z'.val ∈ A.Q)) ∧
      ∀ z z' : regular S, z.val ∉ E → dist z.val z'.val ≤ exp (-(n:ℝ)) →
        Agree (orbit S z) (orbit S z') {i | |(i:ℝ)| ≤ c₅*n}

/-- The two alignment times and the circuit on the section. -/
def a (x : A.I) (y v : A.J) := forward (A.orbitAt (x,y)) (A.orbitAt (x,v)) 0

/-- B. -/
def b (y : A.J) (x x' : A.I) := backward (A.orbitAt (x,y)) (A.orbitAt (x',y)) 0

/-- Circuit. -/
def circuit (x x' : A.I) (y v : A.J) :=
  A.b y x x' + A.a x' y v + A.b v x' x + A.a x v y

end Block
end Flows.Billiards3D.Section
