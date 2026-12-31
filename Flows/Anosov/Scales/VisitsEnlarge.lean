module

public import Flows.Anosov.Scales.VisitsShiftBounds

/-! # Enlarging displacement constants -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Records

/-- Movement bounds.
Increase the common constant for both coordinate estimates. -/
theorem Movement.enlarge {τ : ℝ → ℝ → ℝ → ℝ → ℝ} {J : Set ℝ}
    {η C D d x y M : ℝ} (h : Movement τ J η C d x y M)
    (hd : 0 ≤ d) (hm : 0 ≤ M) (hc : C ≤ D) : Movement τ J η D d x y M := by
  refine ⟨h.1.trans hc,h.2.1.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right hc (by positivity)
  intro u hu z hz
  exact (h.2.2 u hu z hz).trans (by gcongr)

/-- Image estimates.
Keep the same weight and exponent when increasing the constant. -/
theorem image_enlarge {L : Measure (ℝ × ℝ × ℝ)} {E : Set ℝ} {m κ C D U : ℝ}
    (h : ImageBound L E m κ C U) (hu : 0 ≤ U) (hc : C ≤ D) : ImageBound L E m κ D U :=
  le_trans h (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hu))

end Flows.Anosov.Visits
