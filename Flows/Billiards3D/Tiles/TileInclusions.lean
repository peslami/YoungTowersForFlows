import Flows.Billiards3D.Tiles.TileSquare

/-! # TileInclusions -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {U V : Type} {X : U → Plane} {Y : V → Plane} {b d δ : ℝ}
    {I : Set U} {J : Set V} {L : U × V → Coordinates}

/-- Restrict each projection separately. -/
def box (I : Set U) (J : Set V) (X : U → Plane) (Y : V → Plane)
    (p q : Plane) (b d : ℝ) :=
  (I ∩ X ⁻¹' square p b) ×ˢ (J ∩ Y ⁻¹' square q d)

/-- The middle halves of both squares give a lower
inclusion. The doubled squares give the upper inclusion.
The two side lengths can be different. -/
theorem inclusions (p q : Plane) (hb : δ ≤ b/4) (hd : δ ≤ d/4)
    (h : ∀ x ∈ I, ∀ y ∈ J, dist (L (x,y)) (X x,Y y) ≤ δ) :
    (I ×ˢ J) ∩ L ⁻¹' (core p b ×ˢ core q d) ⊆ box I J X Y p q b d ∧
    box I J X Y p q b d ⊆ (I ×ˢ J) ∩ L ⁻¹' (wide p b ×ˢ wide q d) := by
  constructor
  · rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,⟨hu,hv⟩⟩
    have hh := h x hx y hy
    rw [Prod.dist_eq,max_le_iff] at hh
    exact ⟨⟨hx,inner_square hu (hh.1.trans hb)⟩,⟨hy,inner_square hv (hh.2.trans hd)⟩⟩
  rintro ⟨x,y⟩ ⟨⟨hx,hu⟩,⟨hy,hv⟩⟩
  have hh := h x hx y hy
  rw [Prod.dist_eq,max_le_iff] at hh
  exact ⟨⟨hx,hy⟩,outer_square hu (hh.1.trans hb),outer_square hv (hh.2.trans hd)⟩

/-- Distinct grid squares in either plane give
disjoint products in the rectangle. -/
theorem separate (p q p' q' : Plane)
    (h : Disjoint (square p b) (square p' b) ∨ Disjoint (square q d) (square q' d)) :
    Disjoint (box I J X Y p q b d) (box I J X Y p' q' b d) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨_,hx⟩,⟨_,hy⟩⟩ ⟨⟨_,hu⟩,⟨_,hv⟩⟩
  exact h.elim (fun h' => Set.disjoint_left.mp h' hx hu)
    (fun h' => Set.disjoint_left.mp h' hy hv)

end Flows.Billiards3D.Section.Tiles
