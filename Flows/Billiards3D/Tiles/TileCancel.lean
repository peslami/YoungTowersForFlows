import Flows.Billiards3D.Tiles.TileBounds

/-! # TileCancel -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {C : ℝ}

/-- Cancel the mass of a common factor. The two
uses of the density estimate cost a factor of C squared. -/
theorem cancel {x y z m n c D q : ℝ} (hc : 1 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < m) (hq : 0 ≤ q) (hp : 0 ≤ c) (hd : 0 ≤ D)
    (hm' : C⁻¹ * (x*y) ≤ m ∧ m ≤ C * (x*y))
    (hn' : C⁻¹ * (z*y) ≤ n ∧ n ≤ C * (z*y))
    (hb : c*q*m ≤ n ∧ n ≤ D*q*m) :
    0 < x ∧ c / C^2 * q ≤ z/x ∧ z/x ≤ D * C^2 * q := by
  have hC := zero_lt_one.trans_le hc
  have hxy : 0 < x*y := pos_of_mul_pos_right (hm.trans_le hm'.2) hC.le
  have h₁ := pos_of_mul_pos_left hxy hy
  have h₂ := pos_of_mul_pos_right hxy hx
  refine ⟨h₁,(le_div_iff₀ h₁).mpr ?_,(div_le_iff₀ h₁).mpr ?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hC h₂)
    calc
      _ = c*q*(C⁻¹ * (x*y)) := by field_simp
      _ ≤ c*q*m := mul_le_mul_of_nonneg_left hm'.1 (by positivity)
      _ ≤ C * (z*y) := hb.1.trans hn'.2
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (mul_pos (inv_pos.mpr hC) h₂)
    calc
      _ = C⁻¹ * (z*y) := by ring
      _ ≤ D*q*m := hn'.1.trans hb.2
      _ ≤ D*q*(C*(x*y)) := mul_le_mul_of_nonneg_left hm'.2 (by positivity)
      _ = _ := by field_simp

end Flows.Billiards3D.Section.Tiles
