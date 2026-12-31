module

public import Flows.Anosov.Passages.TransverseBoxMeasure

/-! # Changing the time origin over each label -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
open Flow

/-- Height translation.
Add a function of the two labels to the time coordinate. -/
def shiftHeight (g : ℝ × ℝ → ℝ) (z : Coordinates) : Coordinates := (z.1,z.2+g z.1)

variable {g : ℝ × ℝ → ℝ} {S : Set Coordinates}

/-- Measurability of shifted sets.
Apply the opposite translation to recognize the image as a preimage. -/
theorem shifted_meas (hg : Measurable g) (hs : MeasurableSet S) :
    MeasurableSet (shiftHeight g '' S) := by
  have he : shiftHeight g '' S = shiftHeight (-g) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [shiftHeight] using hy
    intro hz
    exact ⟨_,hz,by simp [shiftHeight]⟩
  rw [he]
  exact hs.preimage (measurable_fst.prodMk (measurable_snd.add (hg.neg.comp measurable_fst)))

/-- Preservation of product mass.
At each fixed label apply translation invariance of Lebesgue measure. -/
theorem shifted_mass (m : Measure (ℝ × ℝ)) (hg : Measurable g) (hs : MeasurableSet S) :
    (m.prod volume) (shiftHeight g '' S) = (m.prod volume) S := by
  rw [Measure.prod_apply (shifted_meas hg hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro z
  have he : Prod.mk z ⁻¹' (shiftHeight g '' S) =
      (fun t : ℝ => t + -g z) ⁻¹' (Prod.mk z ⁻¹' S) := by
    ext t
    constructor
    · rintro ⟨⟨x,s⟩,hx,hh⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      simpa using hx
    exact fun ht => ⟨_,ht,by simp [shiftHeight]⟩
  rw [he]
  exact (measurePreserving_add_right volume (-g z)).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet

variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {μ : Measure M} {m : Measure (ℝ × ℝ)} {b : Chart M}

/-- Invariance under a change of height.
Use the shifted image within the chart target. -/
theorem InBox.shift (h : InBox μ b m) (hg : Measurable g)
    (hs : MeasurableSet S) (ht : MapsTo (shiftHeight g) S b.target) :
    μ ((b.symm ∘ shiftHeight g) '' S) = (m.prod volume) S := by
  rw [image_comp]
  exact (h _ (image_subset_iff.mpr ht) (shifted_meas hg hs)).trans (shifted_mass m hg hs)

end Flows.Anosov.Transverse
