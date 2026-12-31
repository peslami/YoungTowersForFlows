module

public import Flows.Framework.Sections.SectionWordChart

/-! # First returns and the induced measure on the supported section product -/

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
open Inducing
namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] in
/-- Discarded futures. Any subset of the rectangle
projecting to a null set of futures has zero section measure. -/
theorem omitted (h : D.Equivalent μ ν m) {U : Set X} (hu : MeasurableSet U)
    (hn : ν U = 0) : μ (D.point '' (U ×ˢ univ)) = 0 := by
  let _ : IsFiniteMeasure m := ⟨by rw [h.past]; exact ENNReal.one_lt_top⟩
  rw [h.null _ (hu.prod MeasurableSet.univ),Measure.prod_prod,hn,zero_mul]

/-- No change of mass. Restricting the future coordinate
to the support preserves the mass of the rectangle. -/
theorem mass_chart : μ (range (k.chart h).point) = μ (range D.point) := by
  rw [k.range_chart h]
  have he := omitted h Measure.isClosed_support.measurableSet.compl
    (show ν (ν.supportᶜ) = 0 from ae_iff.mp Measure.support_mem_ae)
  refine le_antisymm (measure_mono (image_subset_range _ _)) (measure_mono_ae ?_)
  rw [ae_subset]
  refine measure_mono_null ?_ he
  rintro _ ⟨⟨⟨x,y⟩,rfl⟩,hx⟩
  exact ⟨(x,y),⟨fun hh => hx ⟨(x,y),⟨hh,mem_univ _⟩,rfl⟩,mem_univ _⟩,rfl⟩

/-- Transfer of future hits. Invariance discards all
inverse iterates of the unsupported part simultaneously. -/
theorem supported_hit (hs : MeasurePreserving P.f μ μ)
    (hv : ∀ᵐ p ∂μ, ∃ j : ℕ, P.f^[j] p ∈ range D.point) :
    ∀ᵐ p ∂μ, ∃ j : ℕ, P.f^[j] p ∈ range (k.chart h).point := by
  have he := measure_eq_zero_iff_ae_notMem.mp (omitted h
    Measure.isClosed_support.measurableSet.compl
    (show ν (ν.supportᶜ) = 0 from ae_iff.mp Measure.support_mem_ae))
  filter_upwards [hv,ae_all_iff.mpr fun j : ℕ => (hs.iterate j).quasiMeasurePreserving.ae he]
    with p hp hh
  obtain ⟨j,⟨x,y⟩,hj⟩ := hp
  refine ⟨j,?_⟩
  rw [k.range_chart h]
  exact ⟨(x,y),⟨by_contra fun hx => hh j ⟨(x,y),⟨hx,mem_univ _⟩,hj⟩,mem_univ _⟩,hj⟩

/-- Strip coverage for the section measure. Transfer
the null complement of the supported strip union to section coordinates. -/
theorem section_cover : ∀ᵐ x ∂μ.restrict (range (k.chart h).point),
    ∃ i, ((k.chart h).coords x).1 ∈ (k.chart h).strip i := by
  let U := (⋃ i, k.piece i)ᶜ
  have hu : MeasurableSet U :=
    (MeasurableSet.iUnion (fun i => (k.back_borel i).measurableSet_range)).compl
  have he := MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := ν)).measurableSet
  have hn : ν (Subtype.val '' U) = 0 := by
    rw [← he.comap_apply]
    exact ae_iff.mp k.cover_core
  have hx := measure_eq_zero_iff_ae_notMem.mp (omitted h (he.measurableSet_image.mpr hu) hn)
  have hm : MeasurableSet (range (k.chart h).point) := h.embedding.measurableSet_range
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hx] with x hxx ht
  obtain ⟨⟨z,y⟩,rfl⟩ := hxx
  rw [(k.chart h).left]
  have hz : z ∈ ⋃ i, k.piece i := by
    exact by_contra fun hh => ht ⟨(z.val,y),⟨mem_image_of_mem Subtype.val (show z ∈ U from hh),
      mem_univ _⟩,rfl⟩
  exact mem_iUnion.mp hz

/-- First-return criterion. Every strip uses the
original number of section steps, with no additional spacing. -/
theorem inducing (hs : MeasurePreserving P.f μ μ)
    (hv : ∀ᵐ p ∂μ, ∃ j : ℕ, P.f^[j] p ∈ range D.point) :
    FirstReturn P.f (range (k.chart h).point) (k.chart h).steps μ :=
  (k.chart h).first_return hs h.embedding.measurableSet_range (k.supported_hit h hs hv)
    (k.section_cover h) (k.first_hit h)

/-- Phase integral. The original section suspension
and the aligned supported rectangle integrate the same bounded Borel tests. -/
theorem phase [IsFiniteMeasure μ] (hs : MeasurePreserving P.f μ μ)
    (hv : ∀ᵐ p ∂μ, ∃ j : ℕ, P.f^[j] p ∈ range D.point) (hp : μ (range D.point) ≠ 0)
    (H : Alignment (k.chart h).rectangle) (ht : Integrable P.τ μ)
    (hτ : ∀ᵐ x ∂μ, 0 ≤ P.τ x) {g : M → ℝ} {L : ℝ}
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, g p ∂P.phase μ) =
      (∫ p, H.timeS p.1 ∂(k.chart h).normalized μ)⁻¹ *
      ∫ p, ψ.segment g (H.stable p) (H.timeS p.1) ∂(k.chart h).normalized μ :=
  (k.chart h).aligned_formula H (by rwa [k.mass_chart h]) (k.inducing h hs hv)
    ((k.chart h).normalized_cover (fun i => (k.back_borel i).measurableSet_range)
      (k.section_cover h)) ht hτ hg hb

end Kept
end Product
end SectionAgreement
end Flows.Framework
