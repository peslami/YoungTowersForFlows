module

public import Flows.Framework.Sections.SectionBranch
public import Mathlib.MeasureTheory.Measure.Support

/-! # Null sets of first-return branches -/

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
open scoped ENNReal

/-- Section product null sets. Only equivalence
with the product measure is needed for the support restriction. -/
structure Equivalent (D : A.Product X Y) (μ : Measure S) (ν : Measure X) (m : Measure Y) : Prop where
  chart : MeasurableEmbedding D.point
  future : ν univ = 1
  past : m univ = 1
  null : ∀ Z, MeasurableSet Z → (μ (D.point '' Z) = 0 ↔ (ν.prod m) Z = 0)

/-- Equivalence from a positive density. The product
density need only be positive almost everywhere. -/
theorem equivalent (hd : MeasurableEmbedding D.point) (hν : ν univ = 1)
    (hm : m univ = 1) (hR : μ (range D.point) ≠ 0)
    {H : X × Y → ℝ} (hH : Measurable H) (hp : ∀ᵐ p ∂ν.prod m, 0 < H p)
    (he : μ.comap D.point = μ (range D.point) •
      (ν.prod m).withDensity (fun p => ENNReal.ofReal (H p))) :
    D.Equivalent μ ν m := by
  refine ⟨hd,hν,hm,?_⟩
  intro Z _
  have ha := withDensity_absolutelyContinuous' hH.ennreal_ofReal.aemeasurable
    (hp.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  rw [← hd.comap_apply,he,smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right hR]
  exact ⟨fun h => ha h,fun h => withDensity_absolutelyContinuous _ _ h⟩

namespace Branch
variable (b : D.Branch f i)

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Image of a vertical strip. This identity holds
before any null sets or unsupported futures are removed. -/
theorem image (Z : Set X) :
    f^[i.1+1] '' (D.point '' ((b.back '' Z) ×ˢ univ)) =
      D.point '' (Z ×ˢ range b.past) := by
  ext s
  constructor
  · rintro ⟨_,⟨⟨_,v⟩,⟨⟨x,hx,rfl⟩,_⟩,rfl⟩,rfl⟩
    exact ⟨(x,b.past v),⟨hx,mem_range_self v⟩,(b.hit x v).symm⟩
  · rintro ⟨⟨x,_⟩,⟨hx,⟨v,rfl⟩⟩,rfl⟩
    exact ⟨_,⟨(b.back x,v),⟨mem_image_of_mem _ hx,mem_univ _⟩,rfl⟩,b.hit x v⟩

/-- Measure of the image. Invariance suffices at the
given fixed iterate. Use injectivity to recover the source. -/
theorem image_mass (hf : Injective f) (hs : MeasurePreserving f μ μ)
    (hd : MeasurableEmbedding D.point) (he : MeasurableEmbedding b.past)
    {Z : Set X} (hz : MeasurableSet Z) :
    μ (D.point '' ((b.back '' Z) ×ˢ univ)) = μ (D.point '' (Z ×ˢ range b.past)) := by
  have hm := hd.measurableSet_image.mpr (hz.prod he.measurableSet_range)
  have h := (hs.iterate (i.1+1)).measure_preimage hm.nullMeasurableSet
  rw [← b.image Z,preimage_image_eq _ (hf.iterate _)] at h
  simpa only [b.image] using h

/-- Null-set comparison. Compare the two products before
canceling the mass of the image of the past coordinate. -/
theorem null_iff_mul (h : D.Equivalent μ ν m) (hf : Injective f)
    (hs : MeasurePreserving f μ μ) (hb : MeasurableEmbedding b.back)
    (he : MeasurableEmbedding b.past) {Z : Set X} (hz : MeasurableSet Z) :
    ν (b.back '' Z) = 0 ↔ ν Z * m (range b.past) = 0 := by
  let _ : IsFiniteMeasure m := ⟨by rw [h.past]; exact ENNReal.one_lt_top⟩
  have h₁ := h.null _ ((hb.measurableSet_image.mpr hz).prod MeasurableSet.univ)
  have h₂ := h.null _ (hz.prod he.measurableSet_range)
  rw [b.image_mass hf hs h.chart he hz,h₂,Measure.prod_prod,Measure.prod_prod,h.past,mul_one] at h₁
  exact h₁.symm

/-- Preservation of null sets in both directions.
A strip of positive measure has a past image of positive measure. -/
theorem null_iff (h : D.Equivalent μ ν m) (hf : Injective f)
    (hs : MeasurePreserving f μ μ) (hb : MeasurableEmbedding b.back)
    (he : MeasurableEmbedding b.past) (hi : 0 < ν (D.strip f i)) :
    0 < m (range b.past) ∧ ∀ Z, MeasurableSet Z → (ν (b.back '' Z) = 0 ↔ ν Z = 0) := by
  have hh := b.null_iff_mul h hf hs hb he MeasurableSet.univ
  rw [image_univ,b.covers,h.future,one_mul] at hh
  have hp := mt hh.mpr hi.ne'
  exact ⟨pos_of_ne_zero hp,fun Z hZ => by rw [b.null_iff_mul h hf hs hb he hZ,
    mul_eq_zero,or_iff_left hp]⟩

end Branch
end Product
end SectionAgreement
end Flows.Framework
