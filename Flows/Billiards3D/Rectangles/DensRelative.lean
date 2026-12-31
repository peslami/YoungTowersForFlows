import Flows.Billiards3D.Rectangles.DensRestricted

/-! # DensRelative -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Convert the two upper comparisons into an
absolute bound on the quotient with the same error. -/
theorem relative {a b t : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (hl : ENNReal.ofReal b ≤ ENNReal.ofReal (1+t)*ENNReal.ofReal a)
    (hu : ENNReal.ofReal a ≤ ENNReal.ofReal (1+t)*ENNReal.ofReal b) :
    |a/b-1| ≤ t := by
  have h₁ := ENNReal.toReal_mono (by finiteness) hl
  have h₂ := ENNReal.toReal_mono (by finiteness) hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (show 0 ≤ 1+t by positivity)] at h₁ h₂
  rw [div_sub_one hb.ne',abs_div,abs_of_pos hb,div_le_iff₀ hb,abs_le]
  refine ⟨?_,by linarith only [h₂]⟩
  rcases le_total b a with h|h
  · exact (neg_nonpos.mpr (mul_nonneg ht hb.le)).trans (sub_nonneg.mpr h)
  have := mul_le_mul_of_nonneg_left h ht
  linarith only [this,h₁]

end Flows.Billiards3D.Section.Density
