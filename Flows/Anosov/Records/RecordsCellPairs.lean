module

public import Flows.Anosov.Records.RecordsNestedBounds
public import Flows.Anosov.Records.RecordsCellBands
public import Flows.Anosov.Scales.ScalesNestedPassages

/-! # Two passages attached to one cell -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    {U : Passage.Box A} {K m n : ℕ} {I Q D : ArcCell}
    {b d l l' a : ℝ} {f : ℕ → ℝ → ℝ} {F : ArcPartitions I f a}

/-- Paired cell.
Record two bands and the identification of the forward band with the given cell. -/
structure CellPair (P : Parameters A) (P' : Parameters A.backward)
    (U : Passage.Box A) (b d l l' : ℝ) (n : ℕ) (Q : ArcCell) where
  forward : Band P n l
  reverse : Band P' n l'
  onCell : OnCell U Q b d forward
  paired : Paired forward reverse

/-- Scale of a cell.
Use the widths at both ends. -/
def CellPair.size (R : CellPair P P' U b d l l' n Q) :=
  Scales.scale (R.forward.b-R.forward.a) (R.reverse.b-R.reverse.a) R.forward.whole

/-- Horizontal width.
The scale dominates the initial width. -/
theorem CellPair.width (R : CellPair P P' U b d l l' n Q) : Q.right-Q.left ≤ R.size := by
  rw [size,Scales.scale,R.onCell.left,R.onCell.right]
  exact le_trans (le_add_of_nonneg_right (sub_nonneg.mpr R.reverse.hor.le))
    (le_add_of_nonneg_right (abs_nonneg _))

/-- Nested passages.
Inclusion of cells gives inclusion on the reference arc. -/
theorem CellPair.within (R : CellPair P P' U b d l l' m Q)
    (S : CellPair P P' U b d l l' n D) (hm : m ≤ n) (hd : D.labels ⊆ Q.labels) :
    Within R.forward S.forward := by
  refine ⟨hm,?_,?_,S.onCell.bottom.trans R.onCell.bottom.symm,
    S.onCell.top.trans R.onCell.top.symm⟩
  · rw [S.onCell.chart,R.onCell.chart]
  rw [R.onCell.left,R.onCell.right,S.onCell.left,S.onCell.right]
  exact ArcCell.closed_subset hd

/-- Paired partitions.
Assign passages to every cell. -/
structure CellPairs (F : ArcPartitions I f a) (P : Parameters A) (P' : Parameters A.backward)
    (U : Passage.Box A) (b d l l' : ℝ) (K : ℕ) where
  get : ∀ n, ∀ Q ∈ (F.atBlock n).cells, CellPair P P' U b d l l' (K*n) Q

section
open CellPairs
variable (R : CellPairs F P P' U b d l l' K)

/-- Scale function.
Extend the assigned scale by zero. -/
def CellPairs.value (n : ℕ) (Q : ArcCell) : ℝ := by
  classical
  exact if h : Q ∈ (F.atBlock n).cells then (R.get n Q h).size else 0

/-- Scale on a cell.
Recover the assigned width. -/
theorem CellPairs.value_eq (h : Q ∈ (F.atBlock n).cells) :
    R.value n Q = (R.get n Q h).size := by
  classical
  exact dite_eq_left h

/-- Positive scale.
Use the strict order of the endpoints. -/
theorem CellPairs.positive (h : Q ∈ (F.atBlock n).cells) : 0 < R.value n Q := by
  rw [R.value_eq h]
  exact (sub_pos.mpr Q.lt).trans_le (R.get n Q h).width

/-- Nested record estimates.
Transfer the estimates on nested passages to the cell partitions. -/
theorem CellPairs.bounds (P : Parameters A) (P' : Parameters A.backward) (v : Reference A V)
    {δ B : ℝ} (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1) :
    ∃ L C H c : ℝ, 0 < L ∧ 0 < C ∧ 0 < H ∧ 0 < c ∧
    ∀ (I : ArcCell) (a : ℝ) (f : ℕ → ℝ → ℝ) (F : ArcPartitions I f a) (U : Passage.Box A)
      (b d : ℝ) (K : ℕ) (R : CellPairs F P P' U b d l l' K)
      (h : ℕ → ℝ → ℝ) (Z : Set ℝ),
      (∀ n Q (hq : Q ∈ (F.atBlock n).cells), Record h n Q.labels → (Q.labels ∩ Z).Nonempty →
        (R.get n Q hq).forward.bothEnds v B δ T) → F.Bounds h R.value Z K L C H c := by
  obtain ⟨L,C,H,c,hL,hC,hH,hc,h⟩ := Scales.nested P P' v T hl hl' hB he he'
  refine ⟨L,C,H,c,hL,hC,hH,hc,?_⟩
  intro I a f F U b d K R g Z hg m n hmn Q hq hr hz D hd hs
  rw [R.value_eq hq,R.value_eq hd]
  exact h _ _ _ _ ((R.get m Q hq).within (R.get n D hd) (Nat.mul_le_mul_left K hmn) hs)
    _ _ (R.get m Q hq).paired (R.get n D hd).paired (hg m Q hq hr hz)

end
end Flows.Anosov.Records
