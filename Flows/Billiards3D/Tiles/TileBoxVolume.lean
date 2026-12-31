import Flows.Billiards3D.Tiles.TilePlaneVolume
import Flows.Billiards3D.Tiles.TileAffineVolume

/-! # TileBoxVolume -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {κ a β r : ℝ}

/-- In the coordinates of Q7, compare volume for
a product of squares with the product of the two areas. -/
theorem product_volume {K : ℝ} (f : Local K) (hk : 0 < K)
    (u v : Plane) (b d : ℝ) :
    ENNReal.ofReal (b/2) ^ 2 * ENNReal.ofReal (d/2) ^ 2 ≤
      ENNReal.ofReal (K^4) * volume (f.coord ⁻¹' (core u b ×ˢ core v d)) ∧
    volume (f.coord ⁻¹' (wide u b ×ˢ wide v d)) ≤
      ENNReal.ofReal (K^4) * (ENNReal.ofReal (2*b) ^ 2 * ENNReal.ofReal (2*d) ^ 2) := by
  have h₁ := (f.volume_bounds hk (core u b ×ˢ core v d)).2
  have h₂ := (f.volume_bounds hk (wide u b ×ˢ wide v d)).1
  rw [Measure.volume_eq_prod, Measure.prod_prod, (square_areas u b).1,
    (square_areas v d).1] at h₁
  rw [Measure.volume_eq_prod, Measure.prod_prod, (square_areas u b).2.2,
    (square_areas v d).2.2] at h₂
  exact ⟨h₁,h₂⟩

end Flows.Billiards3D.Section.Tiles
