module

public import Flows.Framework.Sections.SectionOrigins

/-! # Section origins before and after support restriction -/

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
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}
variable {g : S → S} {K L ζ : ℝ}

/-- Backward alignment on all futures. Start at
the preceding section point and reverse the pair for the negative sum. -/
def backwardTime (D : A.Product X Y) (P : SectionMap ψ S)
    (g : S → S) (y : Y) (x z : X) :=
  roofSum g P.τ (g (D.point (z,y))) (g (D.point (x,y)))

/-- Section series before restriction. Use the
absolute bounds furnished by (Q2) at depth zero. -/
structure Flights (D : A.Product X Y) (P : SectionMap ψ S) (g : S → S) (K : ℝ) : Prop where
  measurable : Measurable g
  inverse : LeftInverse g P.f
  stable : ∀ x y v, Summable (roofDiff P.f P.τ (D.point (x,y)) (D.point (x,v))) ∧
    |roofSum P.f P.τ (D.point (x,y)) (D.point (x,v))| ≤ K
  unstable : ∀ y x z, Summable (roofDiff g P.τ (g (D.point (z,y))) (g (D.point (x,y)))) ∧
    |D.backwardTime P g y x z| ≤ K

/-- Unstable origins before restriction. The
reference future can be outside the support of the marginal. -/
def original (D : A.Product X Y) (P : SectionMap ψ S) (g : S → S)
    (z : X) (U : ℝ) (p : X × Y) :=
  ψ.act (D.backwardTime P g p.2 z p.1 - U) (P.embed (D.point p))

namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)

/-- Restricted series. Both sums use the original
section dynamics. -/
theorem series (a : D.Flights P g K) : (k.chart h).Series g K :=
  ⟨a.measurable,a.inverse,fun x => a.stable x,fun y x z => a.unstable y x z⟩

/-- Unstable estimates after restriction. Increase the
constant offset by the bound on the backward alignment, so the change
of reference future delays every observation by a nonnegative amount. -/
theorem unstable_tests [MetricSpace M] (a : D.Flights P g K) {z : X} {U : ℝ}
    (hu : ψ.UnstableTests (D.original P g z U) ζ L) (w : ν.support) (v : Y) :
    ψ.UnstableTests ((k.series h a).alignment w v (U+K)).unstable ζ L := by
  refine (hu.restrict (Subtype.val : ν.support → X) (fun _ _ => rfl)).delay ?_
  intro y
  refine ⟨K + D.backwardTime P g y z w,by linarith only [(abs_le.mp (a.unstable y z w).2).1],?_⟩
  intro x
  change ψ.act (D.backwardTime P g y w x - (U+K)) (P.embed (D.point (x.val,y))) =
    ψ.act _ (ψ.act (D.backwardTime P g y z x - U) (P.embed (D.point (x.val,y))))
  rw [← ψ.add]
  congr 1
  unfold backwardTime
  linarith only [roofSum_add (a.unstable y w x).1 (a.unstable y z w).1]

end Kept
end Product
end SectionAgreement
end Flows.Framework
