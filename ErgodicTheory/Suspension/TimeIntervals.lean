module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral

/-! # Translation of integrals along an orbit

To compare an orbit segment with its translate, add the missing initial
segment to each side. The resulting identity also applies when the
translation exceeds the whole return time.
-/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
namespace Flows.Framework.Tower

/-- Translation of the time interval. Both intervals
are closed at the left endpoint and open at the right. -/
theorem translate (f : ℝ → ℝ≥0∞) (t r : ℝ) :
    (∫⁻ s in Ico 0 r, f (t + s)) = ∫⁻ s in Ico t (t + r), f s := by
  have he : (fun s => t + s) '' Ico 0 r = Ico t (t + r) := by
    ext x
    constructor
    · rintro ⟨s, ⟨hs, hr⟩, rfl⟩
      exact ⟨le_add_of_nonneg_right hs, add_lt_add_right hr _⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x - t, ⟨sub_nonneg.mpr hx, sub_lt_iff_lt_add.mpr (by rwa [add_comm])⟩,
        add_sub_cancel _ _⟩
  rw [← he]
  exact (measurePreserving_add_left volume t).setLIntegral_comp_emb
    (MeasurableEquiv.addLeft t).measurableEmbedding f _

/-- Two consecutive segments. Concatenate the two
integrals without any integrability restriction. -/
theorem concatenate (f : ℝ → ℝ≥0∞) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (∫⁻ s in Ico 0 t, f s) + (∫⁻ s in Ico 0 r, f (t + s)) =
      ∫⁻ s in Ico 0 (t + r), f s := by
  rw [translate, ← lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
    Ico_union_Ico_eq_Ico ht (le_add_of_nonneg_right hr)]

/-- Two subdivisions. One subdivision cuts at the
translation time and the other at the return time. -/
theorem subdivisions (f : ℝ → ℝ≥0∞) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (∫⁻ s in Ico 0 t, f s) + (∫⁻ s in Ico 0 r, f (t + s)) =
    (∫⁻ s in Ico 0 r, f s) + (∫⁻ s in Ico 0 t, f (r + s)) := by
  rw [concatenate f ht hr, concatenate f hr ht, add_comm t r]

end Flows.Framework.Tower
