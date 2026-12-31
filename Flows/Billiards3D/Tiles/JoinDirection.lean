import Flows.Billiards3D.Tiles.TileSquare

/-! # Coordinate increments towards the farther side -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

/-- Increment toward the farther endpoint.
For equal distances choose the direction of increasing coordinate. -/
def toward (u b w d x t : ℝ) :=
  (x ≤ u+b/2 ∧ t-x ∈ Icc d (d+w/100)) ∨ (u+b/2 < x ∧ x-t ∈ Icc d (d+w/100))

/-- Absolute increment. -/
theorem toward_abs {u d x t : ℝ} (hd : 0 ≤ d) (h : toward u b w d x t) :
    |t-x| ∈ Icc d (d+w/100) := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · rwa [abs_of_nonneg (hd.trans h.1)]
  rwa [abs_sub_comm,abs_of_nonneg (hd.trans h.1)]

/-- A half-open interval inside each allowed set. -/
theorem toward_inside {u d x : ℝ} (hx : x ∈ Ico u (u+b)) (hw : 0 < w) (hs : 4*w ≤ b)
    (hd : d ∈ Icc 0 w) :
    ∃ a : ℝ, u ≤ a ∧ a + w/100 ≤ u+b ∧
      ∀ t ∈ Ico a (a+w/100), toward u b w d x t := by
  rcases le_or_gt x (u+b/2) with ha | ha
  · refine ⟨x+d,hx.1.trans (le_add_of_nonneg_right hd.1),by linarith only [hd.2,ha,hw,hs],?_⟩
    intro t ht
    exact Or.inl ⟨ha,by constructor <;> linarith only [ht.1,ht.2]⟩
  refine ⟨x-d-w/100,by linarith only [hd.2,ha,hw,hs],by linarith only [hx.2,hd.1],?_⟩
  intro t ht
  exact Or.inr ⟨ha,by constructor <;> linarith only [ht.1,ht.2]⟩

/-- One interval in the original square for a reverse fiber. -/
theorem toward_reverse {u d t : ℝ} (hw : 0 < w) (hs : 4*w ≤ b)
    (hd : d ∈ Icc 0 w) :
    ∃ a : ℝ, u ≤ a ∧ a+4*w ≤ u+b ∧
      ∀ x ∈ Ico u (u+b), toward u b w d x t → x ∈ Ico a (a+4*w) := by
  refine ⟨max u (min (t-2*w) (u+b-4*w)), le_max_left _ _, ?_, ?_⟩
  · rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [hs]) (min_le_right _ _)
  intro x hx h
  have h' := abs_le.mp (toward_abs hd.1 h).2
  refine ⟨max_le hx.1 (min_le_of_left_le ?_),?_⟩
  · linarith only [hw,hd.2,h'.2]
  rw [← sub_lt_iff_lt_add]
  exact lt_max_of_lt_right (lt_min (by linarith only [hw,hd.2,h'.1])
    (by linarith only [hx.2]))

end Flows.Billiards3D.Section
