import Flows.Billiards3D.Tiles.JoinAtPatch
import Flows.Billiards3D.Tiles.JoinPullSquare

/-! # Square estimates and the common coordinate comparison -/

open Billiard3D Real MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b κ δ c D : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {f : Local K} {X : A.I → Plane} {Y : A.J → Plane}
    {u v : Plane} {I : Set A.I} {J : Set A.J}

/-- One retained product with its two estimates.
The sets are subsets of the original future and past spaces.
The restriction to the future support is made only after selection. -/
structure Block.Prepared (A : Block S) (U : Chart S K) (κ e b δ c D : ℝ)
    (X : A.I → Plane) (Y : A.J → Plane) (u v : Plane) (I : Set A.I) (J : Set A.J) : Prop where
  grid : A.Grid U (10*K^2) κ e b X Y u v I J
  fst : MeasurableSet I
  snd : MeasurableSet J
  future : SquareBounds (A.first.restrict I) X u b δ c D
  past : SquareBounds (A.second.restrict J) Y v b δ c D

/-- A uniform comparison on every square product.
The circuit constant also bounds the enlarged coordinate error. -/
theorem Block.AtPatch.grid (h : A.AtPatch U p κ e f X Y) (u v : Plane) (b : ℝ) :
    A.Grid U (10*K^2) κ e b X Y u v
      ((Prod.fst '' A.patch U p e) ∩ X ⁻¹' square u b)
      ((Prod.snd '' A.patch U p e) ∩ Y ⁻¹' square v b) := by
  have hk := h.chart
  have hK : 2*K ≤ 10*K^2 := by nlinarith only [hk,sq_nonneg (K-1)]
  refine Block.grid_of_patch p f hk (by linarith only [hK,hk]) ?_ h.estimate u v b
  intro x hx y hy
  obtain ⟨hu,ht⟩ := h.coordinates x hx y hy
  exact ⟨hu,ht.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg h.scale.le _))⟩

end Flows.Billiards3D.Section
