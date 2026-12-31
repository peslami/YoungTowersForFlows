module

public import Flows.Framework.Sections.SectionPositive
public import Flows.Framework.ReturnMaps.FirstReturnChart

/-! # Measurable assignment of the restricted inverse branches -/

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

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Regularity from agreement. In the two itinerary
metrics the branch regularity follows from the precise contraction bounds. -/
theorem Branch.regular [StandardBorelSpace S] (b : D.Branch f i)
    (hf : Injective f) (hr : A.Reindexes f) {lam : ℝ} (hl : 0 < lam) :
    let _ := D.futureMetric hl
    let _ := D.pastMetric hl
    let _ := _root_.borel X
    let _ := _root_.borel Y
    Continuous b.back ∧ MeasurableEmbedding b.back ∧ MeasurableEmbedding b.past := by
  intro mX mY sX sY
  obtain ⟨hX,hY,_⟩ := D.coordinates hl
  let _ := hX.1
  let _ := hY.1
  let _ := hX.standard
  let _ := hY.standard
  obtain ⟨hf',hg'⟩ := b.contracts hf hr hl
  let L : NNReal := ⟨exp (-lam*(i.1+1:ℕ)), (exp_pos _).le⟩
  have h₁ := (LipschitzWith.of_dist_le_mul (K := L) hf').continuous
  have h₂ := (LipschitzWith.of_dist_le_mul (K := L) hg').continuous
  exact ⟨h₁,h₁.measurable.measurableEmbedding (b.injective hf).1,
    h₂.measurable.measurableEmbedding (b.injective hf).2⟩

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
namespace Kept
variable (k : D.Kept f ν)

/-- Supported inverse branch. Take all supported
terminal futures and preserve the chosen original word. -/
def back (i : D.Positive f ν) (x : ν.support) : ν.support :=
  ⟨(k.word i).back x,k.maps i x.property⟩

/-- Supported strips. The terminal future is
restricted before taking its image under the inverse branch. -/
def piece (i : D.Positive f ν) := range (k.back i)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Projection of the strip. Inclusion in the original
future space recovers the exact image of the support. -/
theorem projected (i : D.Positive f ν) :
    Subtype.val '' k.piece i = (k.word i).back '' ν.support := by
  ext x
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z,z.property,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,mem_range_self (f := k.back i) ⟨z,hz⟩,rfl⟩

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Injective union. The first word and the terminal
future are determined by the initial future. -/
theorem unique : Injective (uncurry k.back) := by
  rintro ⟨i,x⟩ ⟨j,z⟩ he
  have hh : (k.word i).back x = (k.word j).back z := congrArg Subtype.val he
  have hi : (k.word i).back x ∈ D.strip f i.val := by rw [← (k.word i).covers]; exact mem_range_self _
  have hj : (k.word i).back x ∈ D.strip f j.val := by
    rw [hh,← (k.word j).covers]
    exact mem_range_self _
  obtain rfl : i = j := Subtype.ext (unique_word hi hj)
  exact Prod.ext rfl (Subtype.ext ((k.meas i).injective hh))

/-- Measurable union. The word index is countable.
The domain of supported futures is a Borel subset of the original space. -/
theorem embedding [StandardBorelSpace X] : MeasurableEmbedding (uncurry k.back) := by
  let _ := (Measure.isClosed_support (μ := ν)).measurableSet.standardBorel
  have hm : Measurable (uncurry k.back) := measurable_from_prod_countable_right fun i =>
    ((k.meas i).measurable.comp measurable_subtype_coe).subtype_mk
  exact hm.measurableEmbedding k.unique

/-- Support measure. The included measure equals the
original one because the support has full measure. -/
theorem inclusion (ν : Measure X) :
    MeasurePreserving (Subtype.val : ν.support → X) (ν.comap Subtype.val) ν := by
  have he := MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := ν)).measurableSet
  refine ⟨he.measurable,?_⟩
  rw [he.map_comap,Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae

/-- Coverage on the support. All restricted strips
together still cover a full-measure set. -/
theorem cover_core : ∀ᵐ x ∂ν.comap (Subtype.val : ν.support → X), x ∈ ⋃ i, k.piece i := by
  have he := (inclusion ν).quasiMeasurePreserving
  have hh (i : D.Positive f ν) := measure_eq_zero_iff_ae_notMem.mp (k.full i)
  filter_upwards [he.ae k.cover,he.ae (ae_all_iff.mpr hh)] with x hx hb
  obtain ⟨i,hi⟩ := hx
  have hu : x.val ∈ (k.word i).back '' ν.support := by
    exact by_contra fun h => hb i ⟨hi,h⟩
  rw [← k.projected] at hu
  obtain ⟨z,hz,he⟩ := hu
  exact mem_iUnion.mpr ⟨i,Subtype.ext he ▸ hz⟩

omit [SecondCountableTopology X] in
/-- Positive mass of each restricted strip. Only a null
part of the original strip is discarded. -/
theorem positive (i : D.Positive f ν) :
    0 < (ν.comap (Subtype.val : ν.support → X)) (k.piece i) := by
  have he := MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := ν)).measurableSet
  rw [he.comap_apply,k.projected]
  exact i.property.trans_le (measure_mono_ae (ae_subset.mpr (k.full i)))

end Kept
end Product
end SectionAgreement
end Flows.Framework
