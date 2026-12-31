import Flows.Billiards3D.Tiles.JoinIncrement

/-! # The two separated past squares -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- Opposite past square.
Shift the lower corner by nine tenths of the side in the first coordinate. -/
def opposite (u : Plane) (b : ℝ) : Plane :=
  WithLp.toLp 2 (fun i => if i = 0 then u i+9*b/10 else u i)

/-- Coordinate differences on the opposite squares. -/
theorem opposite_bounds {y z : Plane}
    (hy : y ∈ square u (b/10)) (hz : z ∈ square (opposite u b) (b/10)) :
    8*b/10 ≤ |z 0-y 0| ∧ |z 0-y 0| ≤ b ∧ |z 1-y 1| ≤ b := by
  have h₁ : z 0 ∈ Ico (u 0+9*b/10) (u 0+9*b/10+b/10) := hz 0
  have h₂ : z 1 ∈ Ico (u 1) (u 1+b/10) := hz 1
  refine ⟨le_trans ?_ (le_abs_self _),abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  all_goals linarith only [h₁.1,h₁.2,h₂.1,h₂.2,(hy 0).1,(hy 0).2,(hy 1).1,(hy 1).2]

/-- Lower bound for the scalar product of the increments. -/
theorem increment_inner {t y z : Plane} (hw : 0 < w) (hb : 0 < b) (h : increment u b w x t)
    (hy : y ∈ square v (b/10)) (hz : z ∈ square (opposite v b) (b/10)) :
    7*w*b/10 ≤ |inner ℝ (t-x) (z-y)| := by
  obtain ⟨hx,ht,_⟩ := increment_estimate hw h
  obtain ⟨hv,_,hs⟩ := opposite_bounds hy hz
  have h₁ := mul_le_mul hv hx hw.le (abs_nonneg _)
  have h₂ := mul_le_mul hs ht (abs_nonneg _) hb.le
  rw [← abs_mul] at h₁ h₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  change _ ≤ |(z 0-y 0)*(t 0-x 0)+(z 1-y 1)*(t 1-x 1)|
  have he := abs_sub ( (z 0-y 0)*(t 0-x 0)+(z 1-y 1)*(t 1-x 1)) ((z 1-y 1)*(t 1-x 1))
  rw [add_sub_cancel_right] at he
  linarith only [he,h₁,h₂,mul_pos hw hb]

end Flows.Billiards3D.Section
