module

public import Flows.Anosov.Records.RecordsWaiting
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.Topology.Order.IntermediateValue

/-! # Equal cuts in arc length -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Records

/-- Arc cell.
Keep two strictly ordered endpoints. -/
structure ArcCell where
  left : ℝ
  right : ℝ
  lt : left < right

section
open ArcCell
/-- Closed cell.
Include both endpoints for continuity estimates. -/
def ArcCell.closed (Q : ArcCell) := Icc Q.left Q.right
/-- Assigned labels.
Include the left endpoint only. -/
def ArcCell.labels (Q : ArcCell) := Ico Q.left Q.right
/-- Width.
Use the difference of arc coordinates. -/
def ArcCell.width (Q : ArcCell) (f : ℝ → ℝ) := f Q.right - f Q.left

/-- Equal cuts.
Require equal widths above the prescribed minimum. -/
structure ArcCell.Cuts (Q : ArcCell) (f : ℝ → ℝ) (l : ℝ) where
  count : ℕ
  many : 2 ≤ count
  largest : ∀ m : ℕ, m * l ≤ Q.width f → m ≤ count
  point : ℕ → ℝ
  first : point 0 = Q.left
  last : point count = Q.right
  inc : ∀ i j, i < j → j ≤ count → point i < point j
  sized : Q.width f / count ∈ Ico l (2*l)
  equal : ∀ i, i < count → f (point (i+1)) - f (point i) = Q.width f / count

/-- Size of a piece.
Choose the largest permitted number of pieces. -/
theorem ArcCell.piece_size {l w : ℝ} (hl : 0 < l) (hw : 2*l ≤ w) :
    let n := ⌊w / l⌋₊
    2 ≤ n ∧ (∀ m : ℕ, m*l ≤ w → m ≤ n) ∧ w / n ∈ Ico l (2*l) := by
  intro n
  have hm (m : ℕ) (h : m*l ≤ w) : m ≤ n := Nat.le_floor ((le_div_iff₀ hl).mpr h)
  have hn := hm 2 (by simpa using hw)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h₁ : (n:ℝ)*l ≤ w :=
    (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (by linarith) hl.le))
  have h₂ : w < ((n:ℝ)+1)*l := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  refine ⟨hn,hm,(le_div_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩
  · rw [mul_comm]
    exact h₁
  · nlinarith

/-- Existence of equal cuts.
Use continuity and strict increase of the coordinate. -/
theorem ArcCell.equal_cuts {Q : ArcCell} {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hc : ContinuousOn f Q.closed) (hs : StrictMonoOn f Q.closed)
    (hw : 2*l ≤ Q.width f) : Nonempty (Cuts Q f l) := by
  let n := ⌊Q.width f / l⌋₊
  let d := Q.width f / n
  obtain ⟨hn,hm,hd⟩ := piece_size hl hw
  have hpos : 0 < d := hl.trans_le hd.1
  have hnn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : f Q.left + n*d = f Q.right := by
    unfold d
    rw [mul_div_cancel₀ _ hnn]
    unfold width
    ring
  have h (i : ℕ) : ∃ x, x ∈ Q.closed ∧ (i ≤ n → f x = f Q.left + i*d) := by
    by_cases hi : i ≤ n
    · have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
      have hy : f Q.left + i*d ∈ Icc (f Q.left) (f Q.right) :=
        ⟨le_add_of_nonneg_right (by positivity),
          (add_le_add_right (mul_le_mul_of_nonneg_right hi' hpos.le) _).trans_eq he⟩
      obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc Q.lt.le hc hy
      exact ⟨x,hx,fun _ => hfx⟩
    exact ⟨Q.left,left_mem_Icc.mpr Q.lt.le,fun hi' => (hi hi').elim⟩
  choose u hu heq using h
  refine ⟨⟨n,hn,hm,u,hs.injOn (hu 0) (left_mem_Icc.mpr Q.lt.le) ?_,
    hs.injOn (hu n) (right_mem_Icc.mpr Q.lt.le) ?_,?_,hd,?_⟩⟩
  · simpa using heq 0 (Nat.zero_le n)
  · exact (heq n le_rfl).trans he
  · intro i j hij hj
    rw [← hs.lt_iff_lt (hu i) (hu j), heq i (hij.le.trans hj), heq j hj]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hpos) _
  · intro i hi
    rw [heq (i+1) hi,heq i hi.le,Nat.cast_add,Nat.cast_one]
    change _ = d
    ring

end
end Flows.Anosov.Records
