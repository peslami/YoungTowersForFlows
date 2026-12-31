import Flows.Billiards3D.Tiles.JoinOpposite

/-! # The displacement bounds inside one retained product -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- Two-sided displacement for the selected squares.
The scalar product is at least seven tenths of the band scale in
absolute value. One tenth of that scale absorbs the chart error. -/
theorem increment_circuit {t y z : Plane} {a ρ : ℝ}
    (hw : 0 < w) (hb : 0 < b) (hr : ρ = w*b) (h : increment u b w x t)
    (hy : y ∈ square v (b/10)) (hz : z ∈ square (opposite v b) (b/10))
    (he : |a + inner ℝ (t-x) (z-y)| ≤ ρ/10) :
    ρ/2 ≤ |a| ∧ |a| ≤ 5*ρ := by
  have hl := increment_inner hw hb h hy hz
  have hx := (increment_estimate hw h).2.2
  have hd := opposite_bounds hy hz
  have ht : dist z y ≤ 2*b := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_nonneg b,
      pow_le_pow_left₀ (abs_nonneg _) hd.2.1 2,pow_le_pow_left₀ (abs_nonneg _) hd.2.2 2]
  have hi := abs_real_inner_le_norm (t-x) (z-y)
  rw [← dist_eq_norm,← dist_eq_norm,dist_comm t] at hi
  have hu := hi.trans (mul_le_mul hx ht dist_nonneg (by positivity))
  have hv := abs_sub (a + inner ℝ (t-x) (z-y)) a
  have h₁ := abs_sub (a + inner ℝ (t-x) (z-y)) (inner ℝ (t-x) (z-y))
  rw [add_sub_cancel_left] at hv
  rw [add_sub_cancel_right] at h₁
  constructor <;> linarith only [hr,hl,hu,he,hv,h₁,mul_pos hw hb]

end Flows.Billiards3D.Section
