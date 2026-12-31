import Flows.Billiards3D.Tiles.TileGridMargin
import Flows.Billiards3D.Tiles.TileRimVolume

/-! # TileAffineStrip -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {e b : ℝ}
variable {p x y : Coordinates} {s t : ℝ}
variable {δ K : ℝ} {i j : Index × Index}

/-- Shrinking an enlarged cube by the sum of
the enlargement and the margin gives the original inset. -/
theorem inset_add (p : Coordinates) (b δ t : ℝ) :
    let q : Coordinates := (WithLp.toLp 2 (fun i => p.1 i-δ),WithLp.toLp 2 (fun i => p.2 i-δ))
    inset q (b+2*δ) (δ+t) = inset p b t := by
  intro q
  ext x
  rw [mem_inset,mem_inset]
  apply forall_congr'
  intro i
  have ha : q.1 i = p.1 i-δ := rfl
  have hb : q.2 i = p.2 i-δ := rfl
  rw [ha,hb]
  ring_nf

/-- With a coordinate error at most a quarter of
the side, the enlarged cube lies in the doubled product. -/
theorem inset_wide (p : Coordinates) (hb : 0 < b) (hd : δ ≤ b/4) :
    inset p b (-δ) ⊆ wide p.1 b ×ˢ wide p.2 b := by
  intro x hx
  have h := mem_inset.mp hx
  constructor
  · intro i
    constructor <;> linarith only [hb,hd,(h i).1.1,(h i).1.2]
  intro i
  constructor <;> linarith only [hb,hd,(h i).2.1,(h i).2.2]

/-- The volume of the strip at the affine faces
is controlled by the side cubed and the sum of both widths. -/
theorem affine_strip (p : Coordinates) (hb : 0 < b) (hδ : 0 ≤ δ) (hd : δ ≤ b/4)
    (ht : 0 ≤ t) (hs : 2*t ≤ b) :
    volume.real (inset p b (-δ) \ inset p b t) ≤ 64*(δ+t)*b^3 := by
  let q : Coordinates := (WithLp.toLp 2 (fun i => p.1 i-δ),WithLp.toLp 2 (fun i => p.2 i-δ))
  have hq : inset p b (-δ) = cube q (b+2*δ) := by
    unfold inset q
    simp only [sub_eq_add_neg,mul_neg,neg_neg]
  have hi : inset q (b+2*δ) (δ+t) = inset p b t := inset_add p b δ t
  rw [hq,← hi]
  refine (rim_volume q (by positivity) (by linarith only [hs])).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show b+2*δ ≤ 2*b by linarith only [hb,hd]) 3)
    (by positivity)).trans_eq ?_
  ring

end Flows.Billiards3D.Section.Tiles
