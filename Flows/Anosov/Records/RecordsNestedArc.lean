module

public import Flows.Anosov.Records.RecordsDivision

/-! # Nested partitions of a single arc -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
variable {I : ArcCell} {l : ℝ} {f : ℕ → ℝ → ℝ}

/-- Sequence of partitions.
Specify the initial cell, widths and refinement at every block. -/
structure ArcPartitions (I : ArcCell) (f : ℕ → ℝ → ℝ) (l : ℝ) where
  atBlock : ℕ → ArcPartition I
  start : atBlock 0 = ArcPartition.initial I
  sized : ∀ n, (atBlock n).Sized (f n) l
  cuts : ∀ n, (atBlock n).Divides (atBlock (n+1)) (f (n+1)) l

/-- Existence of nested partitions.
Iterate the refining step under expansion. -/
theorem arc_partitions (hl : 0 < l) (hc : ∀ n, ContinuousOn (f n) I.closed)
    (hs : ∀ n, StrictMonoOn (f n) I.closed) (h₀ : I.width (f 0) ∈ Icc l (2*l))
    (he : ∀ n, ∀ Q : ArcCell, Q.closed ⊆ I.closed → 2 * Q.width (f n) ≤ Q.width (f (n+1))) :
    Nonempty (ArcPartitions I f l) := by
  let P (n : ℕ) := {p : ArcPartition I // p.Sized (f n) l}
  let start : P 0 := ⟨ArcPartition.initial I,by
    intro Q hQ
    obtain rfl := (show Q = I from hQ)
    exact h₀⟩
  have step (n : ℕ) (p : P n) : ∃ q : P (n+1), p.val.Divides q.val (f (n+1)) l := by
    obtain ⟨q,hq,h'⟩ := p.val.refine hl (hc (n+1)) (hs (n+1)) (fun Q hQ =>
      (mul_le_mul_of_nonneg_left (p.property Q hQ).1 (by norm_num : (0:ℝ) ≤ 2)).trans
        (he n Q (ArcCell.closed_subset (p.val.sub Q hQ))))
    exact ⟨⟨q,h'⟩,hq⟩
  choose nextP hnext using step
  let seq : ∀ n, P n := Nat.rec (motive := P) start nextP
  exact ⟨⟨fun n => (seq n).val,rfl,fun n => (seq n).property,fun n => hnext n (seq n)⟩⟩

section
open ArcPartitions
variable (P : ArcPartitions I f l) {D Q : ArcCell} {n m : ℕ} {x : ℝ}

/-- Ancestor.
Pass to any previous block. -/
theorem ArcPartitions.ancestor (h : m ≤ n) (hd : D ∈ (P.atBlock n).cells) :
    ∃ Q ∈ (P.atBlock m).cells, D.labels ⊆ Q.labels := by
  induction h generalizing D with
  | refl => exact ⟨D,hd,Subset.rfl⟩
  | @step i _ ih =>
    obtain ⟨E,he,hde⟩ := (P.cuts i).parent hd
    obtain ⟨F,hf,hef⟩ := ih he
    exact ⟨F,hf,hde.trans hef⟩

/-- Nesting.
Use a common assigned label to identify the ancestor. -/
theorem ArcPartitions.nested (h : m ≤ n) (hq : Q ∈ (P.atBlock m).cells)
    (hd : D ∈ (P.atBlock n).cells) (hx : x ∈ Q.labels) (hx' : x ∈ D.labels) :
    D.labels ⊆ Q.labels := by
  obtain ⟨E,he,hde⟩ := P.ancestor h hd
  exact ((P.atBlock m).unique _ he _ hq _ (hde hx') hx) ▸ hde

/-- Endpoints.
Collect all boundary labels over the blocks. -/
def ArcPartitions.endpoints := ⋃ n, ⋃ Q ∈ (P.atBlock n).cells, ({Q.left,Q.right} : Set ℝ)

/-- Null endpoints.
Apply countability and the singleton hypothesis. -/
theorem ArcPartitions.endpoints_null (ν : Measure ℝ) [NullSingletonClass ν] : ν P.endpoints = 0 := by
  apply Countable.measure_zero
  exact countable_iUnion fun n => ((P.atBlock n).finite.biUnion
    (fun Q _ => (finite_singleton Q.right).insert Q.left)).countable

end
end Flows.Anosov.Records
