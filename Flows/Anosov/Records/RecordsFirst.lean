module

public import Flows.Anosov.Records.RecordsRecurrent

/-! # The stopping record and its predecessor -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q : ArcCell} {l : ℝ} {f : ℕ → ℝ → ℝ} (P : ArcPartitions I f l)
    {h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ} {d x y : ℝ} {m n i j : ℕ}

/-- First record below the scale.
Exclude all earlier crossings. -/
def First (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (d : ℝ) (n : ℕ) (x : ℝ) :=
  P.Below h s d n x ∧ ∀ i < n, ¬ P.Below h s d i x

/-- Preceding record.
Require a record before the crossing and no intervening record. -/
def Precedes (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (d : ℝ) (m n : ℕ) (x : ℝ) :=
  P.First h s d n x ∧ m < n ∧ Record h m (P.cell m x) ∧
    ∀ i, m < i → i < n → ¬ Record h i (P.cell i x)

variable {P}

/-- Unique crossing.
Use minimality of both stopping times. -/
theorem First.unique (hx : P.First h s d n x) (hy : P.First h s d j x) : n = j :=
  le_antisymm (le_of_not_gt fun hn => hx.2 j hn hy.1) (le_of_not_gt fun hj => hy.2 n hj hx.1)

/-- Unique predecessor.
Compare the two proposed preceding records. -/
theorem Precedes.unique (hx : P.Precedes h s d m n x) (hy : P.Precedes h s d i j x) :
    m = i ∧ n = j := by
  obtain rfl := hx.1.unique hy.1
  exact ⟨le_antisymm (le_of_not_gt fun hm => hy.2.2.2 m hm hx.2.1 hx.2.2.1)
    (le_of_not_gt fun hi => hx.2.2.2 i hi hy.2.1 hy.2.2.1),rfl⟩

/-- Existence of a predecessor.
Choose the last record among earlier times. -/
theorem First.preceding (hx : P.First h s d n x) (hi : x ∈ I.labels)
    (hd : d < s 0 I) : ∃ m, P.Precedes h s d m n x := by
  classical
  have hn : 0 < n := by
    by_contra! he
    have h₀ := hx.1.2
    rw [Nat.eq_zero_of_le_zero he,P.start,
      (ArcPartition.initial I).containing_eq (Q := I) rfl hi] at h₀
    exact hd.not_ge h₀
  let S := (Finset.range n).filter (fun i => Record h i (P.cell i x))
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,P.first_record hi⟩⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  refine ⟨S.max' hs,hx,Finset.mem_range.mp h₁,h₂,?_⟩
  intro i hi' hn' hr
  exact hi'.not_ge (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn',hr⟩))

/-- Waiting to the crossing.
Read the first later record at the prescribed delay. -/
theorem Precedes.wait (hx : P.Precedes h s d m n x) :
    m + delay h P.cell m x = n ∧
    ∀ i ≤ m, Record h i (P.cell i x) → d < s i ((P.atBlock i).containing x) := by
  have hmn := hx.2.1
  have hh : Hit h P.cell m x (n-m) := by
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_of_le hmn.le]
    exact hx.1.1.1
  obtain ⟨⟨hp,hr⟩,ht⟩ := delay_spec (show ∃ k, Hit h P.cell m x k from ⟨_,hh⟩)
  constructor
  · have hu := le_of_not_gt (fun hlt => late_iff.mp ((ht (n-m)).mp hlt) _ le_rfl hh)
    have hl := le_of_not_gt (fun hlt => hx.2.2.2 (m+delay h P.cell m x) (by omega) hlt hr)
    omega
  intro i hi hr'
  exact lt_of_not_ge fun hs => hx.1.2 _ (hi.trans_lt hmn) ⟨hr',hs⟩

/-- Common crossing.
Use the common history of every label in the stopping cell. -/
theorem First.same (hx : P.First h s d n x) (hq : Q ∈ (P.atBlock n).cells)
    (hx' : x ∈ Q.labels) (hy : y ∈ Q.labels) : P.First h s d n y := by
  have hh (i) (hi : i ≤ n) : P.Below h s d i y ↔ P.Below h s d i x := by
    unfold Below cell
    rw [P.history hi hq hx' y hy]
  exact ⟨(hh n le_rfl).mpr hx.1,fun i hi h' => hx.2 i hi ((hh i hi.le).mp h')⟩

end Flows.Anosov.Records.ArcPartitions
