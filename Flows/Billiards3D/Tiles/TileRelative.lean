import Flows.Billiards3D.Tiles.TileMarginal
import Flows.Billiards3D.Exchange.Exchange

/-! # TileRelative -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {b d : ℝ}

variable {A : Block S}
variable {c D : ℝ}

/-- Pulling a section set back through the block
chart uses exactly the reciprocal of the full block mass. -/
theorem in_block (A : Block S) (s : Set (A.I × A.J)) :
    A.mass.real s = ((flat S).real A.Q)⁻¹ * (flat S).real (A.point '' s) := by
  rw [measureReal_def,Block.mass,smul_apply,smul_eq_mul,A.embedded.comap_apply,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  rfl

/-- The two estimates on the original section imply
a relative estimate for the normalized mass. -/
theorem relative [IsFiniteMeasure (flat S)] {V W : Set (A.I × A.J)}
    (hc : 0 < c) (hD : 0 < D) (hb : 0 < b)
    (h : (flat S).real (A.point '' V) ∈ Icc (c*b^4) (D*b^4))
    (h' : (flat S).real (A.point '' W) ∈ Icc (c*(d^2*b^2)) (D*(d^2*b^2))) :
    0 < A.mass.real V ∧
      A.mass.real W ∈ Icc (c/D*(d/b)^2*A.mass.real V) (D/c*(d/b)^2*A.mass.real V) := by
  have hp : 0 < (flat S).real A.Q := ENNReal.toReal_pos A.positive.ne' (measure_ne_top _ _)
  rw [in_block,in_block]
  refine ⟨mul_pos (inv_pos.mpr hp) (lt_of_lt_of_le (by positivity) h.1),?_,?_⟩
  · rw [mul_left_comm (c/D*(d/b)^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left h.2 (by positivity)) ?_
    exact le_trans (le_of_eq (by field_simp)) h'.1
  rw [mul_left_comm (D/c*(d/b)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans h'.2 (le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (by positivity)))
  exact le_of_eq (by field_simp)

end Flows.Billiards3D.Section.Tiles
