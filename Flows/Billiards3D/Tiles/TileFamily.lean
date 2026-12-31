import Flows.Billiards3D.Tiles.TileNearFraction
import Flows.Billiards3D.Tiles.TileRimSum
import Flows.Billiards3D.Tiles.TileSelectedCells

/-! # TileFamily -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}

/-- Fix the affine adjustment and both readings
once per selected cube. Every retained grid product uses those
same functions. -/
structure Family (A : Block S) (U : Chart S K) (F : Set (Index × Index)) (e b δ : ℝ) where
  affine : F → Local K
  X : F → A.I → Plane
  Y : F → A.J → Plane
  chart : 1 ≤ K
  scale : 0 < e
  side_pos : 0 < b
  error : δ ≤ b/4
  inside : A.Q ⊆ U.domain
  close : ∀ j : F, ∀ x ∈ Prod.fst '' A.patch U (base e j) e,
    ∀ y ∈ Prod.snd '' A.patch U (base e j) e,
      dist ((affine j).coord (U.coord (A.point (x,y)))) (X j x,Y j y) ≤ δ

namespace Family
variable (P : Family A U F e b δ)

/-- An index consists of a selected cell and
one affine grid product passing the margin test in that cell. -/
abbrev Key := {k : F × (Index × Index) // fits (P.affine k.1) (base e k.1) e b k.2}
/-- Product. -/
def product (k : P.Key) :=
  tile A U (base e k.val.1) e b (P.X k.val.1) (P.Y k.val.1) k.val.2
/-- Piece. -/
def piece (k : P.Key) := A.point '' P.product k
/-- Union. -/
def union := ⋃ k : P.Key, P.piece k

/-- Every point of a retained product belongs to
the block and lies strictly inside its own chart cell. -/
theorem member (k : P.Key) {x : M} (hx : x ∈ P.piece k) :
    x ∈ A.Q ∧ x ∈ U.domain ∩ surface S ∧ U.coord x ∈ inset (base e k.val.1) e (K*b) := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hh : A.point z ∈ A.Q := (A.chart z).property
  exact ⟨hh,⟨P.inside hh,regular_subset S (A.inside hh)⟩,
    tile_inset _ P.error (P.close k.val.1) k.property hz⟩

/-- Cell mem. -/
theorem cell_mem (k : P.Key) {x : M} (hx : x ∈ P.piece k) :
    U.coord x ∈ cell e k.val.1 :=
  inset_cell (mul_pos (zero_lt_one.trans_le P.chart) P.side_pos) _ (P.member k hx).2.2

end Family

end Flows.Billiards3D.Section.Tiles
