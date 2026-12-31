module

public import Flows.Anosov.Records.RecordsJoint

/-! # The two ordered displacement images -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} [MeasurableSpace X] {E : Set X}
    (μ : Measure (X × X × X × ℝ))

/-- First image.
Retain the starting point, first label and full multiplier. -/
def firstImage := μ.map fun p => (p.1,p.2.1,p.2.2.2)
/-- Second image.
Use the two labels and unit multiplier. -/
def secondImage := μ.map fun p => (p.2.1,p.2.2.1,(1:ℝ))

/-- First origin.
Project onto the starting point. -/
theorem first_origin (he : MeasurableSet E) :
    firstImage μ (E ×ˢ univ ×ˢ univ) = μ.map Prod.fst E := by
  rw [firstImage, Measure.map_apply (by fun_prop)
    (he.prod (MeasurableSet.univ.prod MeasurableSet.univ)), Measure.map_apply measurable_fst he]
  congr 1
  ext p
  simp

/-- First destination.
Keep the condition on the multiplier. -/
theorem first_destination (he : MeasurableSet E) (m : ℝ) :
    firstImage μ (univ ×ˢ E ×ˢ Ici m) = μ.map Prod.snd (E ×ˢ univ ×ˢ Ici m) := by
  rw [firstImage, Measure.map_apply (by fun_prop)
    (MeasurableSet.univ.prod (he.prod measurableSet_Ici)), Measure.map_apply measurable_snd
      (he.prod (MeasurableSet.univ.prod measurableSet_Ici))]
  congr 1
  ext p
  simp

/-- Second origin.
Read the first label without a multiplier condition. -/
theorem second_origin (he : MeasurableSet E) :
    secondImage μ (E ×ˢ univ ×ˢ univ) = μ.map Prod.snd (E ×ˢ univ ×ˢ univ) := by
  rw [secondImage, Measure.map_apply (by fun_prop)
    (he.prod (MeasurableSet.univ.prod MeasurableSet.univ)), Measure.map_apply measurable_snd
      (he.prod (MeasurableSet.univ.prod MeasurableSet.univ))]
  congr 1

/-- Second destination.
Use the unit multiplier and the second label. -/
theorem second_destination (he : MeasurableSet E) (m : ℝ) :
    secondImage μ (univ ×ˢ E ×ˢ Ici m) =
      if m ≤ 1 then μ.map Prod.snd (univ ×ˢ E ×ˢ univ) else 0 := by
  rw [secondImage, Measure.map_apply (by fun_prop)
    (MeasurableSet.univ.prod (he.prod measurableSet_Ici)), Measure.map_apply measurable_snd
      (MeasurableSet.univ.prod (he.prod MeasurableSet.univ))]
  split_ifs with h
  · congr 1
    ext p
    simp [h]
  have hm : (fun p : X × X × X × ℝ => (p.2.1,p.2.2.1,(1:ℝ))) ⁻¹' (univ ×ˢ E ×ˢ Ici m) = ∅ := by
    ext p
    simp [h]
  rw [hm,measure_empty]

end Flows.Anosov.Records
