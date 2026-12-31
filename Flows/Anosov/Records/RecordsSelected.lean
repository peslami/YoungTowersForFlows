module

public import Flows.Anosov.Records.RecordsNestedBounds
public import Flows.Anosov.Records.RecordsTriples

/-! # Stopping intervals inside an admissible record -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q : ArcCell} {l d x : ℝ} {f h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ}
    {m n : ℕ} {Z : Set ℝ} {ν : Measure ℝ}

/-- Selected cells.
Collect every first stopping cell inside a fixed record. -/
def selected (F : ArcPartitions I f l) (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ)
    (d : ℝ) (Z : Set ℝ) (Q : ArcCell) : Set (ℕ × ArcCell) :=
  {i | i.2 ∈ (F.atBlock i.1).cells ∧ i.2.labels ⊆ Q.labels ∧
    ∃ x ∈ i.2.labels ∩ Z, F.First h s d i.1 x}

variable {F : ArcPartitions I f l}

/-- Countable selection.
Use finite partitions at countably many times. -/
instance selected_countable : Countable (F.selected h s d Z Q) := by
  have hh : F.selected h s d Z Q ⊆ ⋃ n, Prod.mk n '' (F.atBlock n).cells :=
    fun i hi => mem_iUnion.mpr ⟨i.1,i.2,hi.1,rfl⟩
  exact (Set.Countable.mono hh (countable_iUnion
    (fun n => (F.atBlock n).finite.countable.image (Prod.mk n)))).to_subtype

/-- Stopping time on a cell.
The first stopping time is constant on its labels. -/
theorem selected_first (i : F.selected h s d Z Q) (hx : x ∈ i.val.2.labels) :
    F.First h s d i.val.1 x := by
  obtain ⟨y,hy,he⟩ := i.property.2.2
  exact he.same i.property.1 hy.1 hx

/-- Disjoint selection.
Use uniqueness of the first stopping time. -/
theorem selected_disjoint :
    Pairwise (Disjoint on (fun i : F.selected h s d Z Q => i.val.2.labels)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  have he := (selected_first i hx).unique (selected_first j hy)
  apply hij
  apply Subtype.ext
  exact Prod.ext he ((F.atBlock i.val.1).unique _ i.property.1 _
    (he.symm ▸ j.property.1) x hx hy)

/-- Cover by selected cells.
Locate the stopping cell after an admissible record. -/
theorem selected_cover (hq : F.Admissible h s d Z m Q) (hx : x ∈ Q.labels ∩ Z)
    (hn : F.First h s d n x) :
    ∃ i : F.selected h s d Z Q, x ∈ i.val.2.labels := by
  have hm : m < n := by
    exact lt_of_not_ge fun hmn =>
      (not_lt_of_ge hn.1.2) (hq.2.2.2 _ hx.1 _ hmn hn.1.1)
  obtain ⟨hd,hy⟩ := (F.atBlock n).contains ((F.atBlock m).sub Q hq.1 hx.1)
  have hh := F.nested hm.le hq.1 hd hx.1 hy
  exact ⟨⟨(n,_),hd,hh,x,⟨hy,hx.2⟩,hn⟩,hy⟩

/-- Stopping family.
Package the disjoint cover and its measurable pieces. -/
def stopping (hq : F.Admissible h s d Z m Q) (hz : MeasurableSet Z)
    (hp : 0 < ν (Q.labels ∩ Z))
    (hv : ∀ n, ∀ D ∈ (F.atBlock n).cells, 0 < ν D.labels)
    (hs : ∀ᵐ x ∂ν, x ∈ I.labels → x ∈ Z → ∃ j n, F.Precedes h s d j n x) :
    Stopping ν (F.selected h s d Z Q) where
  Y := Q.labels ∩ Z
  piece i := i.val.2.labels
  measurable := measurableSet_Ico.inter hz
  pos := hp
  sets _ := measurableSet_Ico
  positive i := hv _ _ i.property.1
  disjoint := fun _ _ hij => (selected_disjoint hij).aedisjoint
  cover := by
    filter_upwards [hs] with x hx hy
    obtain ⟨_,_,hn⟩ := hx ((F.atBlock m).sub _ hq.1 hy.1) hy.2
    exact selected_cover hq hy hn.1

end Flows.Anosov.Records.ArcPartitions
