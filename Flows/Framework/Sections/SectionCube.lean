module

public import Flows.Framework.Sections.SectionTower
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Directed increments in a section cube -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionCube
variable {w b : ℝ}

/-- Increment toward the farther endpoint.
For equal distances choose the direction of increasing coordinate. -/
def directed (u b w d x t : ℝ) :=
  (x ≤ u+b/2 ∧ t-x ∈ Icc d (d+w/100)) ∨ (u+b/2 < x ∧ x-t ∈ Icc d (d+w/100))

/-- Absolute increment. -/
theorem directed_abs {u d x t : ℝ} (hd : 0 ≤ d) (h : directed u b w d x t) :
    |t-x| ∈ Icc d (d+w/100) := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · rwa [abs_of_nonneg (hd.trans h.1)]
  rwa [abs_sub_comm,abs_of_nonneg (hd.trans h.1)]

/-- A half-open interval inside each allowed set. -/
theorem directed_inside {u d x : ℝ} (hx : x ∈ Ico u (u+b)) (hw : 0 < w) (hs : 4*w ≤ b)
    (hd : d ∈ Icc 0 w) :
    ∃ a : ℝ, u ≤ a ∧ a + w/100 ≤ u+b ∧
      ∀ t ∈ Ico a (a+w/100), directed u b w d x t := by
  rcases le_or_gt x (u+b/2) with ha | ha
  · refine ⟨x+d,hx.1.trans (le_add_of_nonneg_right hd.1),by linarith only [hd.2,ha,hw,hs],?_⟩
    intro t ht
    exact Or.inl ⟨ha,by constructor <;> linarith only [ht.1,ht.2]⟩
  refine ⟨x-d-w/100,by linarith only [hd.2,ha,hw,hs],by linarith only [hx.2,hd.1],?_⟩
  intro t ht
  exact Or.inr ⟨ha,by constructor <;> linarith only [ht.1,ht.2]⟩

/-- One interval in the original square for a reverse fiber. -/
theorem directed_preimage {u d t : ℝ} (hw : 0 < w) (hs : 4*w ≤ b)
    (hd : d ∈ Icc 0 w) :
    ∃ a : ℝ, u ≤ a ∧ a+4*w ≤ u+b ∧
      ∀ x ∈ Ico u (u+b), directed u b w d x t → x ∈ Ico a (a+4*w) := by
  refine ⟨max u (min (t-2*w) (u+b-4*w)), le_max_left _ _, ?_, ?_⟩
  · rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [hs]) (min_le_right _ _)
  intro x hx h
  have h' := abs_le.mp (directed_abs hd.1 h).2
  refine ⟨max_le hx.1 (min_le_of_left_le ?_),?_⟩
  · linarith only [hw,hd.2,h'.2]
  rw [← sub_lt_iff_lt_add]
  exact lt_max_of_lt_right (lt_min (by linarith only [hw,hd.2,h'.1])
    (by linarith only [hx.2]))

variable {d : ℕ} {i : Fin d} {x y : EuclideanSpace ℝ (Fin d)}

/-- Secondary terms.
The number of secondary coordinates cancels the dimension
in the prescribed upper bound on each increment. -/
theorem other_coordinates (hw : 0 < w) (hb : 0 < b)
    (hx : ∀ j, j ≠ i → |x j| ≤ w/(100*d))
    (hy : ∀ j, |y j| ≤ b) :
    |∑ j ∈ Finset.univ.erase i, y j * x j| ≤ w*b/100 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by
    intro h
    have := i.isLt
    omega)
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, |y j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, b * (w/(100*d)) := by
      refine le_trans (Finset.sum_le_sum (g := fun _ => b*(w/(100*d))) ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity))
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hy j) (hx j (Finset.mem_erase.mp hj).1) (abs_nonneg _) hb.le
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

/-- The principal coordinate.
The opposite faces give a lower bound independent of dimension.
For the upper bound the two past points may be anywhere in the cube. -/
theorem pairing (hw : 0 < w) (hb : 0 < b)
    (hi : |x i| ∈ Icc w (w+w/100))
    (hx : ∀ j, j ≠ i → |x j| ≤ w/(100*d))
    (hy : ∀ j, |y j| ≤ b) :
    |inner ℝ x y| ≤ 102*w*b/100 ∧
      (8*b/10 ≤ |y i| → 79*w*b/100 ≤ |inner ℝ x y|) := by
  have h := other_coordinates hw hb hx hy
  have h₁ := mul_le_mul (hy i) hi.2 (abs_nonneg _) hb.le
  rw [← abs_mul] at h₁
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  change |∑ j, y j * x j| ≤ _ ∧ (_ → _ ≤ |∑ j, y j * x j|)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  constructor
  · exact (abs_add_le _ _).trans ((add_le_add h h₁).trans_eq (by ring))
  intro hl
  have h₂ := mul_le_mul hl hi.1 hw.le (abs_nonneg _)
  rw [← abs_mul] at h₂
  let S := ∑ j ∈ Finset.univ.erase i, y j * x j
  have he := abs_sub (S+y i*x i) S
  rw [add_sub_cancel_left] at he
  change |S| ≤ _ at h
  change _ ≤ |S+y i*x i|
  linarith only [h₂,h,he]

/-- One testing cube.
Each starting point admits a whole half-open cube of steps
toward the farther faces. Coordinate i has the larger shift. -/
theorem forward_cell (i : Fin d) (u : Fin d → ℝ) (hw : 0 < w)
    (hs : 4*w ≤ b) (hx : ∀ j, x j ∈ Ico (u j) (u j+b)) :
    ∃ a : Fin d → ℝ, ∀ j, u j ≤ a j ∧ a j+w/(100*d) ≤ u j+b ∧
      ∀ t ∈ Ico (a j) (a j+w/(100*d)),
        if j = i then directed (u j) b w w (x j) t
        else directed (u j) b (w/d) 0 (x j) t := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  have hp := zero_lt_one.trans_le hd
  have hu := div_le_self hw.le hd
  have he : w/(100*d) = w/d/100 := by ring
  suffices h : ∀ j, ∃ a : ℝ, u j ≤ a ∧ a+w/(100*d) ≤ u j+b ∧
      ∀ t ∈ Ico (a) (a+w/(100*d)),
        if j = i then directed (u j) b w w (x j) t
        else directed (u j) b (w/d) 0 (x j) t by
    exact Classical.skolem.mp h
  intro j
  by_cases h : j = i
  · obtain ⟨a,ha,ha',ht⟩ := directed_inside (hx j) hw hs (show w ∈ Icc 0 w from ⟨hw.le,le_rfl⟩)
    have hh : w/(100*d) ≤ w/100 := by rw [he]; gcongr
    refine ⟨a,ha,(add_le_add_right hh _).trans ha',fun t h' => ?_⟩
    rw [ite_eq_left h]
    exact ht t ⟨h'.1,h'.2.trans_le (add_le_add_right hh _)⟩
  have hv : 0 < w/d := by positivity
  obtain ⟨a,ha,ha',ht⟩ := directed_inside (hx j) hv (by linarith only [hu,hs])
    (show (0:ℝ) ∈ Icc 0 (w/d) from ⟨le_rfl,hv.le⟩)
  rw [he]
  exact ⟨a,ha,ha',fun t h' => by rw [ite_eq_right h]; exact ht t h'⟩

/-- Reverse fibers.
For fixed endpoint coordinates, all starting points belong to
one testing cube of side four times the displacement scale. -/
theorem reverse_cell (i : Fin d) (u t : Fin d → ℝ) (hw : 0 < w) (hs : 4*w ≤ b) :
    ∃ a : Fin d → ℝ, ∀ j, u j ≤ a j ∧ a j+4*w ≤ u j+b ∧
      ∀ z ∈ Ico (u j) (u j+b),
        (if j = i then directed (u j) b w w z (t j)
        else directed (u j) b (w/d) 0 z (t j)) → z ∈ Ico (a j) (a j+4*w) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  have hu := div_le_self hw.le hd
  let s := fun j => if j = i then w else 0
  have h (j : Fin d) : s j ∈ Icc 0 w := by unfold s; split <;> simp [hw.le]
  choose a ha hb ht using fun j => directed_preimage (u := u j) (t := t j) hw hs (h j)
  refine ⟨a,fun j => ⟨ha j,hb j,?_⟩⟩
  intro z hz hh
  apply ht j z hz
  by_cases hj : j = i
  · simpa only [s,ite_eq_left hj] using hh
  rw [ite_eq_right hj] at hh
  unfold s
  rw [ite_eq_right hj]
  rcases hh with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · exact Or.inl ⟨h₁,h₂,by linarith only [h₃,hu]⟩
  exact Or.inr ⟨h₁,h₂,by linarith only [h₃,hu]⟩

end Flows.Framework.SectionCube
