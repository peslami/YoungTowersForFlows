module

public import Flows.Anosov.Sections.SectionCircuitBand
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # The interval labels and the multiplier -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flows.Framework
variable {I : Set ℝ} {S : ℝ → Measure (ℝ × ℝ × ℝ)}

/-- Forgetting the proofs of label membership. -/
def tripleLabels (I : Set ℝ) : Triple I → ℝ × ℝ × ℝ :=
  Prod.map Subtype.val (Prod.map Subtype.val Subtype.val)

/-- Triples on the original interval subtype.
Restriction by the embedding loses no mass at the required starting labels. -/
def diskTriples (I : Set ℝ) (S : ℝ → Measure (ℝ × ℝ × ℝ)) (x : I) :=
  (S x).comap (tripleLabels I)

/-- The triple labels form a measurable embedding. -/
theorem tripleLabels_embedding (hI : MeasurableSet I) : MeasurableEmbedding (tripleLabels I) :=
  (MeasurableEmbedding.subtype_coe hI).prodMap
    ((MeasurableEmbedding.subtype_coe hI).prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ici))

/-- Measurable family on the interval. -/
theorem diskTriples_measurable (hI : MeasurableSet I) (hS : Measurable S) :
    Measurable (diskTriples I S) := by
  have hf := tripleLabels_embedding hI
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp_rw [diskTriples,hf.comap_apply]
  exact (Measure.measurable_coe (hf.measurableSet_image' hE)).comp
    (hS.comp measurable_subtype_coe)

variable {J Jplus Z : Set ℝ} {ν σ : Measure ℝ} {νI : Measure I} {σJ : Measure J}
    {τ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {η κ ε₀ c C d b : ℝ}

/-- Almost everywhere on the starting labels. -/
theorem ae_on_labels (hI : MeasurableSet I) (hν : νI.map Subtype.val = ν)
    {p : ℝ → Prop} (h : ∀ᵐ u ∂ν.restrict Z, p u) :
    ∀ᵐ x ∂νI.restrict (Subtype.val ⁻¹' Z), p (x : I).val := by
  have hf := MeasurableEmbedding.subtype_coe hI
  rwa [← hν,hf.restrict_map,hf.ae_map_iff] at h

/-- Reading the triples on the interval. -/
theorem AtScale.disk_triples (h : AtScale τ I Jplus Z ν σ w η κ ε₀ c C d S)
    (hI : MeasurableSet I) (hν : νI.map Subtype.val = ν) :
    ∀ᵐ x ∂νI.restrict (Subtype.val ⁻¹' Z),
      (diskTriples I S x).map (tripleLabels I) = S x ∧
      diskTriples I S x univ = 1 := by
  filter_upwards [ae_on_labels hI hν h.triples] with x hx
  have hf := tripleLabels_embedding hI
  have hr : ∀ᵐ p ∂S x, p ∈ range (tripleLabels I) := hx.2.mono fun p hp =>
    ⟨(⟨p.1,hp.1⟩,⟨p.2.1,hp.2.1⟩,⟨p.2.2,hp.2.2⟩),rfl⟩
  have he : (diskTriples I S x).map (tripleLabels I) = S x := by
    rw [diskTriples,hf.map_comap,Measure.restrict_eq_self_of_ae_mem hr]
  exact ⟨he,by simpa only [← he,hf.map_apply,preimage_univ] using hx.1⟩

/-- The circuit mass estimate on the two subtypes.
The initial and terminal circuit times may have opposite sign conventions.
The estimate uses the absolute value in both coordinates. -/
theorem AtScale.disk_window [IsFiniteMeasure σJ]
    (h : AtScale τ I Jplus Z ν σ w η κ ε₀ c C d S)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hν : νI.map Subtype.val = ν)
    (hσ : σJ.map Subtype.val = σ)
    {f : I → I → J → J → ℝ} (hf : ∀ x z y r, |f x z y r| = |τ x z y r|)
    (hb : ∀ᵐ u ∂ν.restrict Z, ENNReal.ofReal b ≤ ((S u).prod (σ.prod σ))
      {p | b*d ≤ |τ p.1.1 p.1.2.1 p.2.1 p.2.2| ∧
        |τ p.1.1 p.1.2.1 p.2.1 p.2.2| ≤ C*d}) :
    ∀ᵐ x ∂νI.restrict (Subtype.val ⁻¹' Z),
      ENNReal.ofReal b ≤ ((diskTriples I S x).prod (σJ.prod σJ))
        {p | b*d ≤ |f p.1.1 p.1.2.1 p.2.1 p.2.2| ∧
          |f p.1.1 p.1.2.1 p.2.1 p.2.2| ≤ C*d} := by
  have hu := MeasurableEmbedding.subtype_coe hJ
  have ht := tripleLabels_embedding hI
  have hm := ht.prodMap (hu.prodMap hu)
  filter_upwards [h.disk_triples hI hν,ae_on_labels hI hν hb] with x hx hh
  rw [← hx.1,← hσ,Measure.map_prod_map σJ σJ hu.measurable hu.measurable,
    Measure.map_prod_map _ _ ht.measurable (hu.prodMap hu).measurable,hm.map_apply] at hh
  simp_rw [hf]
  exact hh

end Flows.Anosov.Visits
