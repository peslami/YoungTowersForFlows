module

public import Flows.Framework.Sections.SectionMarginals
public import Flows.Framework.Suspension.RectangleLaw

/-! # Rectangle law for section words -/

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
namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)

/-- Return data. The two clocks and the shift
use the same alignment. -/
def branches (H : Alignment (k.chart h).rectangle) :
    BranchData ν.support Y (D.Positive P.f ν) :=
  ⟨H.shift,k.back,(k.chart h).e,H.timeS,H.timeU⟩

/-- Injectivity on the strips. Equal arrivals determine
the same word by their pasts, then the same point by invertibility. -/
theorem return_inj (hf : Injective P.f) :
    InjOn (k.chart h).rectangle.R {p | ∃ i, p.1 ∈ (k.chart h).strip i} := by
  rintro ⟨x,y⟩ ⟨i,hx⟩ ⟨z,v⟩ ⟨j,hz⟩ he
  rw [(k.chart h).rectangle.branch i x hx y,(k.chart h).rectangle.branch j z hz v] at he
  obtain rfl : i = j := Subtype.ext (common_arrival hf (k.word i) (k.word j) (Prod.mk.inj he).2)
  apply h.embedding.injective
  apply hf.iterate ((k.chart h).length i)
  change P.f^[(k.chart h).length i] ((k.chart h).point (x,y)) = P.f^[(k.chart h).length i] ((k.chart h).point (z,v))
  rw [(k.chart h).branch i x hx y,(k.chart h).branch i z hz v]
  exact congrArg (k.chart h).point he

/-- Invariant rectangle law. The original normalized
measure has the marginals of (Q1). Any everywhere positive Borel version
of the density on the supported product can be used. -/
theorem law [IsFiniteMeasure μ] (H : Alignment (k.chart h).rectangle)
    (hf : Injective P.f) (hs : MeasurePreserving P.f μ μ)
    (hv : ∀ᵐ p ∂μ, ∃ j : ℕ, P.f^[j] p ∈ range D.point)
    (hp : μ (range D.point) ≠ 0) {ρ : Measure (X × Y)}
    (he : μ.comap D.point = μ (range D.point) • ρ)
    (hν : MeasurePreserving Prod.fst ρ ν) (hm : MeasurePreserving Prod.snd ρ m)
    {J : X × Y → ℝ} (hJ : Measurable J)
    (hd : ρ = (ν.prod m).withDensity (fun p => ENNReal.ofReal (J p)))
    {G : ν.support × Y → ℝ} (hG : Measurable G) (hg : ∀ p, 0 < G p)
    (ha : ∀ᵐ p ∂(ν.comap (Subtype.val : ν.support → X)).prod m, J (p.1,p.2) = G p) :
    RectangleLaw (k.branches h H) k.advance k.piece (k.chart h).rectangle.R
      (ν.comap Subtype.val) m ((k.chart h).normalized μ) G where
  fst := (k.marginals h hp he hν hm).1
  snd := (k.marginals h hp he hν hm).2
  density := k.density h hp he hJ hd ha
  measurable := hG
  positive := hg
  sets i := (k.back_borel i).measurableSet_range
  cover := k.cover_core
  mass i := (k.positive i).ne'
  disjoint i j hij := by
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    exact hij (congrArg Prod.fst (k.unique (a₁ := (j,v)) (a₂ := (i,u)) hv)).symm
  separate i j hij := by
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    exact hij (Subtype.ext (common_arrival hf (k.word i) (k.word j) hv.symm))
  future := k.measurable.1
  past i := (k.stable i).measurable
  inverse i := (k.back_borel i).measurable
  inside i x := mem_range_self x
  right i x := (k.recover i x).1
  left i x hx := by
    obtain ⟨u,rfl⟩ := hx
    rw [(k.recover i u).1]
    rfl
  branch i := Eventually.of_forall fun p hh => (k.chart h).rectangle.branch i p.1 hh p.2
  invariant := (k.chart h).normalized_invariant (k.inducing h hs hv)
  injective := ⟨_,(k.chart h).normalized_cover (fun i => (k.back_borel i).measurableSet_range)
    (k.section_cover h),k.return_inj h hf⟩

end Kept
end Product
end SectionAgreement
end Flows.Framework
