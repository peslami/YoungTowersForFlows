module

public import Flows.Framework.Sections.SectionAgreement

/-! # The two Borel coordinates of a section rectangle -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

/-- Product of regular states. Use only the pointwise
agreement assertions of (Q1) and a nonempty Borel image. No measurable
structure on the labels is assumed. -/
structure Product (A : SectionAgreement S) (X Y : Type*) where
  point : X × Y → S
  inj : Injective point
  borel : MeasurableSet (range point)
  base : X × Y
  forward : ∀ x y v (n : ℕ), A.agree 0 n (point (x,y)) (point (x,v))
  backward : ∀ y x z (n : ℕ), A.agree (-n) 0 (point (x,y)) (point (z,y))

namespace Product
variable (D : A.Product X Y)

/-- Future labels. Hold the reference past fixed. -/
def future (x : X) := A.future (D.point (x,D.base.2))

/-- Past labels. Hold the reference future fixed. -/
def past (y : Y) := A.past (D.point (D.base.1,y))

/-- Coordinate independence. The opposite label can be
changed at any finite depth. -/
theorem pair (x : X) (y : Y) :
    (A.future (D.point (x,y)),A.past (D.point (x,y))) = (D.future x,D.past y) := by
  apply Prod.ext <;> funext n
  · exact (A.future_eq _ _ n).mpr (by simpa using D.forward x y D.base.2 (n+1))
  · exact (A.past_eq _ _ n).mpr (by simpa using D.backward y x D.base.1 (n+1))

/-- Separation of the labels. Fix the opposite coordinate
and use the injectivity of the two itineraries taken together. -/
theorem injective : Injective D.future ∧ Injective D.past := by
  constructor
  · intro x z he
    have hh := (D.pair x D.base.2).trans ((congrArg (fun t => (t,D.past D.base.2)) he).trans
      (D.pair z D.base.2).symm)
    exact (Prod.mk.inj (D.inj (A.injective hh))).1
  · intro y v he
    have hh := (D.pair D.base.1 y).trans ((congrArg (fun t => (D.future D.base.1,t)) he).trans
      (D.pair D.base.1 v).symm)
    exact (Prod.mk.inj (D.inj (A.injective hh))).2

variable [StandardBorelSpace S]

/-- Borel factors. The two itinerary ranges are sections
of the Borel set obtained by coding all states of the rectangle. -/
theorem ranges : MeasurableSet (range D.future) ∧ MeasurableSet (range D.past) := by
  let code := fun p => (A.future p,A.past p)
  have he : MeasurableEmbedding code :=
    (A.measurable.1.prodMk A.measurable.2).measurableEmbedding A.injective
  have hh : code '' range D.point = range D.future ×ˢ range D.past := by
    ext z
    constructor
    · rintro ⟨_,⟨⟨x,y⟩,rfl⟩,rfl⟩
      change (A.future _,A.past _) ∈ _
      rw [D.pair]
      exact ⟨mem_range_self _,mem_range_self _⟩
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      exact ⟨_,mem_range_self (x,y),(D.pair x y).trans (Prod.ext hx hy)⟩
  have hm := he.measurableSet_image.mpr D.borel
  rw [hh] at hm
  have hf : Measurable (fun t : ℕ → ℕ => (t,D.past D.base.2)) :=
    measurable_id.prodMk measurable_const
  have hp : Measurable (fun t : ℕ → ℕ => (D.future D.base.1,t)) :=
    measurable_const.prodMk measurable_id
  constructor
  · simpa [preimage_ofPred_eq,prod,mem_range_self] using hf hm
  · simpa [preimage_ofPred_eq,prod,mem_range_self] using hp hm

variable {lam : ℝ}

/-- Future distance. The depth of the first
different class is measured from the common index zero. -/
@[instance_reducible] def futureMetric (hl : 0 < lam) : MetricSpace X :=
  separation.metric D.injective.1 (exp_pos (-lam)) (exp_lt_one_iff.mpr (by linarith))

/-- Past distance. Use the same exponential rate
for the reversed interval. -/
@[instance_reducible] def pastMetric (hl : 0 < lam) : MetricSpace Y :=
  separation.metric D.injective.2 (exp_pos (-lam)) (exp_lt_one_iff.mpr (by linarith))

/-- Borel coordinates and chart. The itinerary metrics
give precisely the Borel coordinates required for the tower. -/
theorem coordinates (hl : 0 < lam) :
    let _ := D.futureMetric hl
    let _ := D.pastMetric hl
    let _ := _root_.borel X
    let _ := _root_.borel Y
    BorelCoordinate X ∧ BorelCoordinate Y ∧ MeasurableEmbedding D.point := by
  let _ := D.futureMetric hl
  let _ := D.pastMetric hl
  let _ := _root_.borel X
  let _ := _root_.borel Y
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : BorelSpace Y := ⟨rfl⟩
  have hf := (show Topology.IsEmbedding D.future from
    ⟨⟨rfl⟩,D.injective.1⟩).measurableEmbedding D.ranges.1
  have hp := (show Topology.IsEmbedding D.past from
    ⟨⟨rfl⟩,D.injective.2⟩).measurableEmbedding D.ranges.2
  let _ := standard_of_embedding hf
  let _ := standard_of_embedding hp
  have hh : Measurable D.point := by
    apply ((A.measurable.1.prodMk A.measurable.2).measurableEmbedding A.injective
      ).measurable_comp_iff.mp
    have he : (fun p => (A.future p,A.past p)) ∘ D.point = Prod.map D.future D.past :=
      funext fun p => D.pair _ _
    rw [he]
    exact hf.measurable.prodMap hp.measurable
  exact ⟨separation.coordinate hf.measurable D.injective.1 (exp_pos (-lam))
    (exp_lt_one_iff.mpr (by linarith)),separation.coordinate hp.measurable D.injective.2
    (exp_pos (-lam)) (exp_lt_one_iff.mpr (by linarith)),hh.measurableEmbedding D.inj⟩

end Product
end SectionAgreement
end Flows.Framework
