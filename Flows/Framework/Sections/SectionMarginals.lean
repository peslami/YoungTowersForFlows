module

public import Flows.Framework.Sections.SectionClockTail

/-! # Restriction of the normalized product to supported futures -/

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
variable {ρ : Measure (X × Y)}

/-- Unchanged restriction. Supported futures discard a
set of zero section measure. -/
theorem restrict_chart : μ.restrict (range (k.chart h).point) = μ.restrict (range D.point) := by
  rw [k.range_chart h]
  apply Measure.restrict_congr_set
  have he := measure_eq_zero_iff_ae_notMem.mp (omitted h
    Measure.isClosed_support.measurableSet.compl
    (show ν (ν.supportᶜ) = 0 from ae_iff.mp Measure.support_mem_ae))
  filter_upwards [he] with s hs
  refine ⟨fun h => image_subset_range _ _ h,?_⟩
  rintro ⟨⟨x,y⟩,rfl⟩
  exact ⟨(x,y),⟨by_contra fun hx => hs ⟨(x,y),⟨hx,mem_univ _⟩,rfl⟩,mem_univ _⟩,rfl⟩

/-- Original normalized measure. Inclusion of the
supported product restores the full normalized chart measure. -/
theorem transfer [IsFiniteMeasure μ] (hp : μ (range D.point) ≠ 0)
    (he : μ.comap D.point = μ (range D.point) • ρ) :
    MeasurePreserving (Prod.map (Subtype.val : ν.support → X) (id : Y → Y))
      ((k.chart h).normalized μ) ρ := by
  have hi : Measurable (Prod.map (Subtype.val : ν.support → X) (id : Y → Y)) :=
    measurable_subtype_coe.prodMap measurable_id
  refine ⟨hi,h.chart.map_injective ?_⟩
  rw [Measure.map_map h.chart.measurable hi]
  change (((k.chart h).normalized μ).map (k.chart h).point) = _
  rw [ReturnChart.normalized,Measure.map_smul,
    ((k.chart h).chart_measure h.embedding.measurableSet_range).map_eq,k.mass_chart h,
    k.restrict_chart h,← h.chart.map_comap,he,Measure.map_smul,smul_smul,
    ENNReal.inv_mul_cancel hp (measure_ne_top _ _),one_smul]
  · exact h.chart.measurable.aemeasurable
  · exact (k.chart h).chart.aemeasurable

/-- Both marginals. Projection to the future commutes
with inclusion. The past coordinate is unchanged. -/
theorem marginals [IsFiniteMeasure μ] (hp : μ (range D.point) ≠ 0)
    (he : μ.comap D.point = μ (range D.point) • ρ)
    (hν : MeasurePreserving Prod.fst ρ ν) (hm : MeasurePreserving Prod.snd ρ m) :
    MeasurePreserving Prod.fst ((k.chart h).normalized μ)
      (ν.comap (Subtype.val : ν.support → X)) ∧
    MeasurePreserving Prod.snd ((k.chart h).normalized μ) m := by
  have hh := k.transfer h hp he
  refine ⟨⟨measurable_fst,?_⟩,hm.comp hh⟩
  apply (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe measurable_fst,(inclusion ν).map_eq]
  exact (hν.comp hh).map_eq

/-- Product density on the support. The version of
the density on the support may differ on a set of product measure zero. -/
theorem density [IsFiniteMeasure μ] (hp : μ (range D.point) ≠ 0)
    (he : μ.comap D.point = μ (range D.point) • ρ)
    {H : X × Y → ℝ} (hH : Measurable H)
    (hd : ρ = (ν.prod m).withDensity (fun p => ENNReal.ofReal (H p)))
    {G : ν.support × Y → ℝ}
    (hg : ∀ᵐ p ∂(ν.comap (Subtype.val : ν.support → X)).prod m, H (p.1,p.2) = G p) :
    (k.chart h).normalized μ = ((ν.comap (Subtype.val : ν.support → X)).prod m).withDensity
      (fun p => ENNReal.ofReal (G p)) := by
  let _ : IsFiniteMeasure ν := ⟨by rw [h.future]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure m := ⟨by rw [h.past]; exact ENNReal.one_lt_top⟩
  have hi : MeasurableEmbedding (Prod.map (Subtype.val : ν.support → X) (id : Y → Y)) :=
    (MeasurableEmbedding.subtype_coe (Measure.isClosed_support (μ := ν)).measurableSet).prodMap
      MeasurableEmbedding.id
  have ht := (inclusion ν).prod (MeasurePreserving.id m)
  apply hi.map_injective
  rw [(k.transfer h hp he).map_eq,hd]
  ext U hU
  rw [Measure.map_apply hi.measurable hU,withDensity_apply _ hU,
    withDensity_apply _ (hi.measurable hU)]
  refine ((ht.restrict_preimage hU).lintegral_comp hH.ennreal_ofReal).symm.trans ?_
  exact lintegral_congr_ae (ae_restrict_of_ae (hg.mono fun _ h' => congrArg ENNReal.ofReal h'))

end Kept
end Product
end SectionAgreement
end Flows.Framework
