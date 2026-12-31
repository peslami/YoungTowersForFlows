module

public import Flows.Framework.Sections.SectionBranchMass
public import Mathlib.Dynamics.Ergodic.Conservative

/-! # Restriction of the return branches to the support -/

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

namespace Branch
variable (b : D.Branch f i)

/-- Image of the full-measure support. The image of its
complement in the branch is null. -/
theorem full [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (h : D.Equivalent μ ν m) (hf : Injective f)
    (hs : MeasurePreserving f μ μ) (hb : MeasurableEmbedding b.back)
    (he : MeasurableEmbedding b.past) (hi : 0 < ν (D.strip f i)) :
    ν (D.strip f i \ b.back '' ν.support) = 0 := by
  have hh := ((b.null_iff h hf hs hb he hi).2 _
    Measure.isClosed_support.measurableSet.compl).mpr
    (show ν (ν.supportᶜ) = 0 from ae_iff.mp Measure.support_mem_ae)
  refine measure_mono_null ?_ hh
  rw [← b.covers]
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  exact ⟨x,fun hc => hx (mem_image_of_mem _ hc),rfl⟩

/-- Preservation of the support. Apply null-set
equivalence to the inverse image of each open neighborhood. -/
theorem preserves [TopologicalSpace X] [OpensMeasurableSpace X]
    (h : D.Equivalent μ ν m) (hf : Injective f)
    (hs : MeasurePreserving f μ μ) (hb : MeasurableEmbedding b.back)
    (he : MeasurableEmbedding b.past) (hi : 0 < ν (D.strip f i)) (hc : Continuous b.back) :
    MapsTo b.back ν.support ν.support := by
  intro x hx
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hu
  obtain ⟨V,hV,ho,hx'⟩ := mem_nhds_iff.mp hu
  have hp := hx (b.back ⁻¹' V) (hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hx'))
  have hh := (b.null_iff h hf hs hb he hi).2 _ (hb.measurable ho.measurableSet)
  exact lt_of_lt_of_le (pos_of_ne_zero (mt hh.mp hp.ne'))
    (measure_mono ((image_preimage_subset _ _).trans hV))

omit [MeasurableSpace Y] in
/-- First return after restriction. The original
first return lands in the supported rectangle, and an earlier visit
to that rectangle would have been a visit to the original one. -/
theorem retained [TopologicalSpace X] (x : ν.support) (y : Y) :
    IsLeast {j : ℕ | 0 < j ∧ f^[j] (D.point (b.back x,y)) ∈
      D.point '' (ν.support ×ˢ univ)} (i.1+1) := by
  have hh := b.first x y
  refine ⟨⟨hh.1.1,(x.val,b.past y),⟨x.property,mem_univ _⟩,(b.hit x y).symm⟩,?_⟩
  rintro j ⟨hj,p,_,he⟩
  exact hh.2 ⟨hj,p,he⟩

end Branch

/-- Coverage by first words. Recurrence on the finite
section suffices. Use product equivalence to discard a set of futures
only after showing that nonreturn is independent of the past. -/
theorem Equivalent.cover [IsFiniteMeasure μ] (h : D.Equivalent μ ν m)
    (hf : D.Saturated f) (hs : MeasurePreserving f μ μ) : ∀ᵐ x ∂ν, ∃ i, x ∈ D.strip f i := by
  let R := range D.point
  let P := fun x n => 0 < n ∧ f^[n] (D.point (x,D.base.2)) ∈ R
  let Z := {x | ¬∃ n, P x n}
  have hZ : MeasurableSet Z := by
    have hv (n : ℕ) : MeasurableSet {x | P x n} :=
      (MeasurableSet.const _).inter (((hs.measurable.iterate n).comp
        (h.chart.measurable.comp (measurable_id.prodMk measurable_const))) D.borel)
    exact (show MeasurableSet {x | ∃ n, P x n} from by
      rw [ofPred_exists]; exact MeasurableSet.iUnion hv).compl
  have hh : μ (D.point '' (Z ×ˢ univ)) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs.conservative.ae_mem_imp_frequently_image_mem
      D.borel.nullMeasurableSet] with s hk
    rintro ⟨⟨x,y⟩,⟨hx,_⟩,rfl⟩
    obtain ⟨n,hn,⟨u,v⟩,he⟩ := frequently_atTop.mp (hk (mem_range_self _)) 1
    obtain ⟨w,hw⟩ := hf.forward hn he.symm D.base.2
    exact hx ⟨n,hn,(u,w),hw.symm⟩
  let _ : IsFiniteMeasure m := ⟨by rw [h.past]; exact ENNReal.one_lt_top⟩
  have hz := (h.null _ (hZ.prod MeasurableSet.univ)).mp hh
  rw [Measure.prod_prod,h.past,mul_one] at hz
  filter_upwards [show ∀ᵐ x ∂ν, x ∉ Z from ae_iff.mpr (by simpa using hz)] with x hx
  have he : ∃ n, P x n := not_not.mp hx
  let n := Nat.find he
  have hn : P x n := Nat.find_spec he
  have hs' : D.First f x D.base.2 n := ⟨hn,fun _ h' => Nat.find_min' he h'⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1.ne'
  exact ⟨(l,D.future x l),⟨by rw [hl] at hs'; exact hs',rfl⟩⟩

end Product
end SectionAgreement
end Flows.Framework
