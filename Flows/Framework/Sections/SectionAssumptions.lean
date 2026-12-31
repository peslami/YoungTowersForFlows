module

public import Flows.Framework.Sections.SectionJoint

/-! # Quantitative section hypotheses for constructing the return tower -/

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
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {g : S → S} {lam C K L ζ : ℝ}

/-- Section data for the return tower. Use the
regular section as the domain. Its measure and the original suspended
measure have mass one. The agreement coordinates are fixed before
choosing the supported words. The geometric estimates on boxes enter
separately. -/
structure TowerData (D : A.Product X Y) [MetricSpace X] [MetricSpace Y]
    (P : SectionMap ψ S) (μ : Measure S) (ν : Measure X) (m : Measure Y) where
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
  joint : D.Joint μ ν m J L
  lam : ℝ
  rates : D.Rates P.f lam
  C : ℝ
  constant : 1 ≤ C
  K : ℝ
  flights : D.Flights P g K
  contraction : ∀ y x z (n : ℕ),
    dist (P.embed (g^[n] (D.point (x,y)))) (P.embed (g^[n] (D.point (z,y)))) ≤
      C*exp (-lam*n)*dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y)))
  backward : ∀ y x z, |D.backwardTime P g y x z| ≤
    C*dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y)))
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

variable [MetricSpace X] [MetricSpace Y]

namespace TowerData
variable (t : D.TowerData P μ ν m)

/-- Regularity of every word. Both coordinate maps
are measurable embeddings and the future branch is continuous. -/
theorem regular [BorelSpace X] [BorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    (t : D.TowerData P μ ν m) {i} (w : D.Branch P.f i) :
    Continuous w.back ∧ MeasurableEmbedding w.back ∧ MeasurableEmbedding w.past := by
  let L : NNReal := ⟨exp (-t.lam),(exp_pos _).le⟩
  have h₁ := (LipschitzWith.of_dist_le_mul (K := L) (t.rates.inverse i w)).continuous
  have h₂ := (LipschitzWith.of_dist_le_mul (K := L) (t.rates.past i w)).continuous
  have hi := w.injective t.flights.inverse.injective
  exact ⟨h₁,h₁.measurable.measurableEmbedding hi.1,h₂.measurable.measurableEmbedding hi.2⟩

variable [BorelSpace X] [BorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [SecondCountableTopology X]

/-- All supported return words. Select the
entire family before choosing the grouping length. -/
def words (t : D.TowerData P μ ν m) : D.Kept P.f ν :=
  let _ : IsFiniteMeasure μ := ⟨t.mass.trans_lt ENNReal.one_lt_top⟩
  Classical.choice (kept t.joint.equiv t.saturation t.invariant t.flights.inverse.injective
    t.shift (fun _ => t.regular))

/-- Origins on supported words. The past and
future references are arbitrary inside the supported product. -/
def origins (t : D.TowerData P μ ν m) (w : ν.support) (v : Y) :=
  (t.words.series t.joint.equiv t.flights).alignment w v (t.U+t.K)

end TowerData
end Product
end SectionAgreement
end Flows.Framework
