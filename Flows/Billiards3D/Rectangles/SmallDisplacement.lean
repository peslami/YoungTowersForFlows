import Flows.Billiards3D.Rectangles.SmallSlopeData

/-! # SmallDisplacement -/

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
variable {β b s lam D R e κ : ℝ} {G : A.I × A.J → ℝ} {a : ℝ}

/-- In the two coordinate planes the circuit
displacement has the negative Euclidean pairing as its main
term. All constants here precede the return spacing. -/
theorem displacement (d : Control T) (h : A.SlopeData z I J β b r t)
    (hs : A.Sides z I J B s) (hc : Angles.Size d z C) (h₁ : A.Q1 G a)
    (ha : Alignment T lam β b D) (hb : 0 < b) (hD : D ≤ R) (hR : 1 ≤ R)
    (he : 0 < e) (he' : e ≤ 1) (hκ : κ ∈ Ioc (0:ℝ) 1)
    (hr : r ≤ R*e) (ht : t ≤ R*e^(1+κ)) (hu : 3*s ≤ R*e^(1+κ))
    (hw : 3*s + 2*C*r ≤ R*e) {x x' x₀ : A.I} {y v y₀ : A.J}
    (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hv : v ∈ J) (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J) :
    |A.circuit x x' y v +
      ⟪(B (x',y₀)).1 - (B (x,y₀)).1,(B (x₀,v)).2 - (B (x₀,y)).2⟫| ≤
      40*R^4 * e^(2+κ) := by
  have hY := (hs.lift_size d hc hy hv hx₀ (h.chord _ hx₀ _ hx₀ _ hy _ hv)).trans hw
  have hm (i) (hi : i ∈ I) (j) (hj : j ∈ J) :=
    And.intro (h.slow i hi j hj) ((h.velocity i hi j hj).trans hr)
  rw [← (Angles.axis z).inner_lift]
  exact circuit_bound d h₁ ha hb hD hR he he' hκ z _ _ x x' y v hY
    (hm x hx y hy) (hm x' hx' y hy) (hm x' hx' v hv) (hm x hx v hv)
    (h.first hs hr ht hu hx hx' hy hy₀) (h.first hs hr ht hu hx hx' hv hy₀)
    (h.second hs d hr ht hu hx hy hv hx₀) (h.second hs d hr ht hu hx' hy hv hx₀)

end SlopeData

end Block

end Flows.Billiards3D.Section
