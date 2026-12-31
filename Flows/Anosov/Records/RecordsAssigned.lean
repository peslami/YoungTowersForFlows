module

public import Flows.Anosov.Records.RecordsNestedArc
public import Flows.Anosov.Records.RecordsDelay

/-! # Measurably assigning a cell -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
variable {I Q : ArcCell} {l x : ℝ} {f : ℕ → ℝ → ℝ}

section
open ArcPartition
variable (P : ArcPartition I)

open Classical in
/-- Containing cell.
Assign each label to its unique half-open cell. -/
def ArcPartition.containing (x : ℝ) : ArcCell :=
  if hx : x ∈ I.labels then (P.cover x hx).choose else I

/-- Containment.
Recover both membership conditions for labels in the original interval. -/
theorem ArcPartition.contains (hx : x ∈ I.labels) :
    P.containing x ∈ P.cells ∧ x ∈ (P.containing x).labels := by
  rw [containing,dite_eq_left hx]
  exact (P.cover x hx).choose_spec

/-- Uniqueness.
Identify the assigned cell from any known cell. -/
theorem ArcPartition.containing_eq (hQ : Q ∈ P.cells) (hx : x ∈ Q.labels) : P.containing x = Q :=
  let h := P.contains (P.sub Q hQ hx)
  P.unique _ h.1 Q hQ x h.2 hx

/-- Measurability of cell conditions.
Use a finite union over each partition. -/
theorem ArcPartition.measurable_cases (R : ArcCell → Prop) : MeasurableSet {x | R (P.containing x)} := by
  have he : {x | R (P.containing x)} =
      (I.labelsᶜ ∩ { _x : ℝ | R I}) ∪
        ⋃ Q ∈ P.cells, Q.labels ∩ { _x : ℝ | R Q} := by
    ext x
    rw [mem_union,mem_iUnion₂]
    constructor
    · intro h
      by_cases hx : x ∈ I.labels
      · exact Or.inr ⟨_,(P.contains hx).1,(P.contains hx).2,h⟩
      · exact Or.inl ⟨hx,by simpa only [mem_ofPred_eq,containing,dite_eq_right hx] using h⟩
    rintro (⟨hx,h⟩ | ⟨Q,hq,hx,h⟩)
    · rw [mem_ofPred_eq,containing,dite_eq_right hx]
      exact h
    rw [mem_ofPred_eq,P.containing_eq hq hx]
    exact h
  rw [he]
  exact (measurableSet_Ico.compl.inter (MeasurableSet.const _)).union
    (MeasurableSet.biUnion P.finite.countable fun _ _ =>
      measurableSet_Ico.inter (MeasurableSet.const _))

end

section
open ArcPartitions
variable (P : ArcPartitions I f l) (h : ℕ → ℝ → ℝ)

/-- Current interval.
Read the assigned labels at the given block. -/
def ArcPartitions.cell (n : ℕ) (x : ℝ) := ((P.atBlock n).containing x).labels

/-- Common history.
All labels in the same cell have the same ancestors. -/
theorem ArcPartitions.history {m n : ℕ} (hm : m ≤ n) (hq : Q ∈ (P.atBlock n).cells)
    (hx : x ∈ Q.labels) : ∀ y ∈ Q.labels,
    (P.atBlock m).containing y = (P.atBlock m).containing x := by
  obtain ⟨E,he,hqe⟩ := P.ancestor hm hq
  intro y hy
  rw [(P.atBlock m).containing_eq he (hqe hy),(P.atBlock m).containing_eq he (hqe hx)]

/-- Measurable record condition.
Use the assignment of cells. -/
theorem ArcPartitions.measurable_record (n : ℕ) : MeasurableSet {x | Record h n (P.cell n x)} :=
  (P.atBlock n).measurable_cases fun Q => Record h n Q.labels

/-- Measurable waiting time.
Apply the measurable delay construction to the partitions. -/
theorem ArcPartitions.delay_measurable (n : ℕ) : Measurable (delay h P.cell n) :=
  measurable_delay (P.measurable_record h) n

end
end Flows.Anosov.Records
