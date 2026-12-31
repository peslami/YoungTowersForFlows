module

public import Flows.Framework.Sections.SectionChartBounds

/-! # Tests in the two itinerary metrics -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
open Filter Topology SectionGrid
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {μ : Measure S} {lam : ℝ}

/-- Section assumptions before the geometric test.
Use the original two marginal measures. The joint density assertion
may use the measurable embedding obtained from the itinerary argument.
The two alignment estimates concern ordinary partial sums. -/
structure ReturnTests (D : A.Product X Y) [MeasurableSpace X] [MeasurableSpace Y] [MetricSpace X] [MetricSpace Y]
    (P : SectionMap ψ S) (μ : Measure S) (lam : ℝ) where
  ν : Measure X
  m : Measure Y
  mass : μ univ = 1
  phase : P.phase μ univ = 1
  invariant : MeasurePreserving P.f μ μ
  shift : A.Reindexes P.f
  g : S → S
  a : ℝ
  b : ℝ
  lower : 0 < a
  upper : 0 < b
  roof : ∀ p, P.τ p ∈ Icc a b
  J : X → Y → ℝ
  L : ℝ
  joint : MeasurableEmbedding D.point → D.Joint μ ν m J L
  C : ℝ
  constant : 1 ≤ C
  measurable : Measurable g
  inverse : LeftInverse g P.f
  forward : ∀ x y v, FlightBounds P.f P.τ (D.point (x,y)) (D.point (x,v)) lam
    (C*dist (P.embed (D.point (x,y))) (P.embed (D.point (x,v))))
  reverse : ∀ y x z, FlightBounds g P.τ (g (D.point (z,y))) (g (D.point (x,y))) lam
    (C*dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y))))
  contraction : ∀ y x z (n : ℕ),
    dist (P.embed (g^[n] (D.point (x,y)))) (P.embed (g^[n] (D.point (z,y)))) ≤
      C*exp (-lam*n)*dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y)))
  saturation : D.Saturated P.f
  β : ℝ
  r : ℝ
  frequency : 0 < β
  rate : 0 < r
  visits : SectionVisits P.f μ (range D.point) β r C
  near : ∀ y x z (n : ℕ), A.agree 0 n (D.point (x,y)) (D.point (z,y)) →
    dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y))) ≤ C*exp (-lam*n)
  stable : ∀ y v x z (n : ℕ), A.agree 0 n (D.point (x,y)) (D.point (z,y)) →
    |roofSum P.f P.τ (D.point (x,y)) (D.point (x,v)) -
     roofSum P.f P.τ (D.point (z,y)) (D.point (z,v))| ≤ C*exp (-lam*n)
  ratio : ∀ᵐ y ∂m, ∀ᵐ p ∂ν.prod ν, ∀ᵐ v ∂m, ∀ n : ℕ,
    A.agree 0 n (D.point (p.1,y)) (D.point (p.2,y)) →
      |J p.1 y * J p.2 v / (J p.1 v * J p.2 y) - 1| ≤ C*exp (-lam*n)
  c : ℝ
  decay : 0 < c
  late : ∀ x y v g, UnitLip g → ∀ t : ℝ, C ≤ t →
    (∫ s in Ico (-1:ℝ) 1,
      |g (ψ.act (t+s) (P.embed (D.point (x,v)))) -
       g (ψ.act (t+s-roofSum P.f P.τ (D.point (x,y)) (D.point (x,v)))
         (P.embed (D.point (x,y))))|^2) ≤ C*exp (-c*(t-C))
  z : X
  U : ℝ
  ζ : ℝ
  exponent : 0 < ζ
  tests : ψ.UnstableTests (D.original P g z U) ζ C


namespace ReturnTests
variable [MeasurableSpace X] [MeasurableSpace Y] [MetricSpace X] [MetricSpace Y]
    (q : D.ReturnTests P μ lam)

/-- Four signed flight sums on the original product. -/
def displacementTime (x z : X) (y v : Y) :=
  D.backwardTime P q.g y x z + roofSum P.f P.τ (D.point (z,y)) (D.point (z,v)) +
    D.backwardTime P q.g v z x + roofSum P.f P.τ (D.point (x,v)) (D.point (x,y))

/-- Return data after choosing the itinerary metrics.
Only the flight bounds at all hits are used to recover summability.
The geometric test is still imposed on the original product. -/
def data (he : MeasurableEmbedding D.point) (hr : D.Rates P.f lam)
    {B : ℝ} (hd : ∀ p r, dist (P.embed (D.point p)) (P.embed (D.point r)) ≤ B) :
    D.TowerData P μ q.ν q.m := by
  let hf := flights hr.positive (zero_le_one.trans q.constant) q.measurable
    q.inverse hd q.forward q.reverse
  exact ⟨q.mass,q.phase,q.invariant,q.shift,q.g,q.a,q.b,q.lower,q.upper,q.roof,
    q.J,q.L,q.joint he,lam,hr,q.C,q.constant,q.C*B,hf.1,q.contraction,hf.2,q.saturation,
    q.β,q.r,q.frequency,q.rate,q.visits,q.near,q.stable,q.ratio,q.c,q.decay,q.late,
    q.z,q.U,q.ζ,q.exponent,q.tests⟩

end ReturnTests

end Product
end SectionAgreement
end Flows.Framework
