import Flows.Billiards3D.Rectangles.SmallExceptions

/-! # SmallCube -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- The two coordinates of each plane vary by at
most the side length. The product metric uses the larger norm. -/
theorem plane_bound {x y p : Plane} (he : 0 ≤ e)
    (hx : ∀ i, x i ∈ Icc (p i) (p i + e))
    (hy : ∀ i, y i ∈ Icc (p i) (p i + e)) : dist x y ≤ 2*e := by
  have h (i : Fin 2) : dist (x i) (y i) ^ 2 ≤ e^2 := by
    apply pow_le_pow_left₀ dist_nonneg _ 2
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [(hx i).1,(hx i).2,(hy i).1,(hy i).2]
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith only [h 0,h 1,sq_nonneg e]⟩

/-- Cube bound. -/
theorem cube_bound {x y p : Coordinates} (he : 0 ≤ e)
    (hx : x ∈ cube p e) (hy : y ∈ cube p e) : dist x y ≤ 2*e := by
  rw [Prod.dist_eq]
  exact max_le (plane_bound he (fun i => (hx i).1) fun i => (hy i).1)
    (plane_bound he (fun i => (hx i).2) fun i => (hy i).2)

end Flows.Billiards3D.Section.Block
