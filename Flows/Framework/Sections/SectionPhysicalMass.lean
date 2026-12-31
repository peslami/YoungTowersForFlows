module

public import Flows.Framework.Sections.SectionPhysical

/-! # Restoring the normalized section measure -/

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
variable [MetricSpace X] [MetricSpace Y]
namespace TowerData
variable (t : D.TowerData P μ ν m)
variable [BorelSpace X] [BorelSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [SecondCountableTopology X]
variable (w : ν.support) (v : Y)
open SectionGrid
variable (Z : Set M) (he : MeasurableEmbedding P.embed)

/-- The normalized area is the normalized return measure. -/
theorem region_mass :
    (t.region w v Z he).mass = (t.words.chart t.joint.equiv).normalized μ := by
  let F := (t.words.chart t.joint.equiv).point
  have hf : MeasurableEmbedding F := t.joint.equiv.embedding
  have hp : (t.region w v Z he).point = P.embed ∘ F := funext (t.region_point w v Z he)
  have hc : (μ.map P.embed).comap (P.embed ∘ F) = μ.comap F := by
    ext W
    rw [(he.comp hf).comap_apply,hf.comap_apply,image_comp,he.map_apply,
      Set.preimage_image_eq _ he.injective]
  have hm : μ.comap F = (μ.restrict (range F)).map (t.words.chart t.joint.equiv).coords := by
    apply hf.map_injective
    rw [hf.map_comap]
    exact ((t.words.chart t.joint.equiv).chart_measure hf.measurableSet_range).map_eq.symm
  unfold Region.mass
  rw [hp]
  change (μ.map P.embed (range (P.embed ∘ F)))⁻¹ •
    ((μ.map P.embed).comap (P.embed ∘ F)) = _
  rw [hc,hm,range_comp,he.map_apply,Set.preimage_image_eq _ he.injective]
  rfl

/-- A bounded density on the supported product. -/
theorem region_density :
    ∃ H : ν.support × Y → ℝ, (t.region w v Z he).Density H t.L := by
  obtain ⟨H,h,hb,_⟩ := t.rectangle w v
  refine ⟨H,?_,t.joint.past,h.measurable,hb,(t.region_mass w v Z he).trans h.density⟩
  simpa using ((Kept.inclusion ν).measure_preimage
    MeasurableSet.univ.nullMeasurableSet).trans t.joint.future

/-- Removing unsupported futures once on the section.
The exceptional subset is measured on the original section. -/
theorem retained_ae :
    ∀ᵐ p ∂μ.map P.embed, p ∈ range P.embed ∧
      (p ∈ range (P.embed ∘ D.point) → p ∈ (t.region w v Z he).Q) := by
  apply (he.ae_map_iff).mpr
  have hn := measure_eq_zero_iff_ae_notMem.mp (Kept.omitted t.joint.equiv
    Measure.isClosed_support.measurableSet.compl
    (show ν (ν.supportᶜ) = 0 from ae_iff.mp Measure.support_mem_ae))
  filter_upwards [hn] with p hp
  refine ⟨mem_range_self _,?_⟩
  rintro ⟨⟨x,y⟩,hh⟩
  have hx : x ∈ ν.support := by
    by_contra hn
    exact hp ⟨(x,y),⟨hn,mem_univ _⟩,he.injective hh⟩
  exact ⟨(⟨x,hx⟩,y),hh⟩

/-- Physical inclusion into the original product.
The four clocks give exactly the circuit of the supported origins. -/
def physicalInclusion :
    (t.region w v Z he).Inclusion (P.embed ∘ D.point) t.temporal where
  i := Subtype.val
  j := id
  fst := measurable_subtype_coe
  snd := measurable_id
  point x y := t.region_point w v Z he (x,y)
  circuit x z y a := (t.origins w v).circuit x z y a
  regular := {p | p ∈ range P.embed ∧ (p ∈ range (P.embed ∘ D.point) → p ∈ (t.region w v Z he).Q)}
  full := t.retained_ae w v Z he
  subset _ h := h.1
  restore _ h := h.1.2 h.2

end TowerData
end Product
end SectionAgreement
end Flows.Framework
