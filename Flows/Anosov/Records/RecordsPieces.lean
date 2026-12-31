module

public import Flows.Anosov.Records.RecordsCuts

/-! # Assigned intervals of the equal cuts -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Records.ArcCell
variable {Q D : ArcCell} {f : ℝ → ℝ} {l x : ℝ}

/-- Closed inclusion.
Pass from half-open cells to closed cells. -/
theorem closed_subset (h : D.labels ⊆ Q.labels) : D.closed ⊆ Q.closed :=
  let b := (Ico_subset_Ico_iff D.lt).mp h
  Icc_subset_Icc b.1 b.2

section
open Cuts
variable (C : Cuts Q f l)

/-- Cut piece.
Use consecutive ordered cut points. -/
def Cuts.piece (i : Fin C.count) : ArcCell :=
  ⟨C.point i,C.point (i+1),C.inc i (i+1) (Nat.lt_succ_self _) i.isLt⟩

/-- Width of a piece.
Verify both uniform bounds. -/
theorem Cuts.size (i : Fin C.count) : (C.piece i).width f ∈ Ico l (2*l) := by
  change f (C.point (i.val+1)) - f (C.point i.val) ∈ _
  rw [C.equal i i.isLt]
  exact C.sized

/-- Containment.
Keep the assigned labels in their parent cell. -/
theorem Cuts.inside (i : Fin C.count) : (C.piece i).labels ⊆ Q.labels := by
  apply Ico_subset_Ico
  · change Q.left ≤ C.point i.val
    rw [← C.first]
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with h|h
    · exact le_of_eq (congrArg C.point h)
    · exact (C.inc 0 i.val h i.isLt.le).le
  · change C.point (i.val+1) ≤ Q.right
    rw [← C.last]
    rcases eq_or_lt_of_le (show i.val+1 ≤ C.count from i.isLt) with h|h
    · exact le_of_eq (congrArg C.point h)
    · exact (C.inc _ _ h le_rfl).le

/-- Coverage.
Every assigned label belongs to a piece. -/
theorem Cuts.cover (hx : x ∈ Q.labels) : ∃ i, x ∈ (C.piece i).labels := by
  have h : x ∈ Ico (C.point 0) (C.point C.count) := by rwa [C.first,C.last]
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico C.count C.point h)
  exact ⟨⟨i,Finset.mem_range.mp hi⟩,hx⟩

/-- Uniqueness.
Two pieces sharing an assigned label have equal indices. -/
theorem Cuts.unique {i j : Fin C.count} (hi : x ∈ (C.piece i).labels)
    (hj : x ∈ (C.piece j).labels) : i = j := by
  have h (a b : Fin C.count) (ha : x ∈ (C.piece a).labels) (hb : x ∈ (C.piece b).labels)
      (hab : a < b) : False := by
    have he : C.point (a.val+1) ≤ C.point b.val := by
      rcases eq_or_lt_of_le (show a.val+1 ≤ b.val from hab) with ht|ht
      · exact le_of_eq (congrArg C.point ht)
      · exact (C.inc _ _ ht b.isLt.le).le
    exact (not_lt_of_ge (he.trans hb.1)) ha.2
  exact le_antisymm (le_of_not_gt (h j i hj hi)) (le_of_not_gt (h i j hi hj))

end
end Flows.Anosov.Records.ArcCell
