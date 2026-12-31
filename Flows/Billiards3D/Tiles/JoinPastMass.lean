import Flows.Billiards3D.Tiles.JoinSelected

/-! # The two restrictions of the past coordinate -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

variable [IsFiniteMeasure μ] {F : X → Plane} {δ c D : ℝ} {J : Set X}

/-- Mass of a tenth square for the normalized past.
The original past measure is first restricted to the past set and
then divided by its mass. -/
theorem tenth_mass (h : SquareBounds (μ.restrict J) F u b δ c D)
    (hj : MeasurableSet J) (hb : 0 < b) (hd : δ ≤ b) (hs : Subsquare u b v (b/10)) :
    ENNReal.ofReal (c/100) ≤
      ((μ J)⁻¹ • μ.restrict J) (J ∩ F ⁻¹' square v (b/10)) := by
  have hp := h.positive
  rw [Measure.restrict_apply_univ] at hp
  have hm := (h.bounds v (b/10) (by linarith only [hb,hd]) hs).1
  have he : c*(b/10/b)^2 = c/100 := by field_simp; ring
  rw [he,Measure.restrict_apply_univ,Measure.restrict_apply (h.measurable (square_measurable _ _)),
    inter_comm] at hm
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hj.inter (h.measurable (square_measurable _ _))),
    inter_eq_left.mpr inter_subset_left]
  exact le_trans (le_of_eq (by
    rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hp.ne'
      (measure_ne_top _ _),one_mul])) (mul_le_mul_right hm (μ J)⁻¹)

/-- Both opposite past squares. -/
theorem opposite_mass (h : SquareBounds (μ.restrict J) F u b δ c D)
    (hj : MeasurableSet J) (hb : 0 < b) (hd : δ ≤ b) :
    ENNReal.ofReal (c/100) ≤
      ((μ J)⁻¹ • μ.restrict J) (J ∩ F ⁻¹' square u (b/10)) ∧
    ENNReal.ofReal (c/100) ≤
      ((μ J)⁻¹ • μ.restrict J) (J ∩ F ⁻¹' square (opposite u b) (b/10)) :=
  ⟨tenth_mass h hj hb hd (opposite_subsquare u hb).1,
    tenth_mass h hj hb hd (opposite_subsquare u hb).2⟩

end Flows.Billiards3D.Section
