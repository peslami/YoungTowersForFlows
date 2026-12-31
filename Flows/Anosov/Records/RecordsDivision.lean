module

public import Flows.Anosov.Records.RecordsPieces

/-! # Refining an arc partition -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Records

/-- Arc partition.
Use finitely many disjoint cells covering the assigned labels. -/
structure ArcPartition (I : ArcCell) where
  cells : Set ArcCell
  finite : cells.Finite
  sub : ∀ Q ∈ cells, Q.labels ⊆ I.labels
  cover : ∀ x ∈ I.labels, ∃ Q ∈ cells, x ∈ Q.labels
  unique : ∀ Q ∈ cells, ∀ D ∈ cells, ∀ x ∈ Q.labels, x ∈ D.labels → Q = D

section
open ArcPartition
variable {I : ArcCell} {l : ℝ} {f : ℝ → ℝ} (P : ArcPartition I)

/-- Initial partition.
Use the full arc as the unique cell. -/
def ArcPartition.initial (I : ArcCell) : ArcPartition I where
  cells := {I}
  finite := finite_singleton _
  sub := by simp
  cover := by simp
  unique := by simp

/-- Width condition.
Control every cell in the current coordinate. -/
def ArcPartition.Sized (f : ℝ → ℝ) (l : ℝ) := ∀ Q ∈ P.cells, Q.width f ∈ Icc l (2*l)

/-- Refinement.
Use the equal cuts in each cell. -/
def ArcPartition.Divides (R : ArcPartition I) (f : ℝ → ℝ) (l : ℝ) :=
  ∀ Q ∈ P.cells, ∃ C : Q.Cuts f l, ∀ i, C.piece i ∈ R.cells

/-- Parent cell.
Recover the previous cell from any child. -/
theorem ArcPartition.Divides.parent {P R : ArcPartition I} (h : P.Divides R f l) {D : ArcCell}
    (hd : D ∈ R.cells) : ∃ Q ∈ P.cells, D.labels ⊆ Q.labels := by
  have hx : D.left ∈ D.labels := ⟨le_rfl,D.lt⟩
  obtain ⟨Q,hq,hx'⟩ := P.cover _ (R.sub D hd hx)
  obtain ⟨C,hc⟩ := h Q hq
  obtain ⟨i,hi⟩ := C.cover hx'
  exact ⟨Q,hq,(R.unique D hd _ (hc i) _ hx hi) ▸ C.inside i⟩

/-- Refining step.
Cut each cell and retain a finite partition. -/
theorem ArcPartition.refine (hl : 0 < l) (hc : ContinuousOn f I.closed) (hs : StrictMonoOn f I.closed)
    (hw : ∀ Q ∈ P.cells, 2*l ≤ Q.width f) :
    ∃ R : ArcPartition I, P.Divides R f l ∧ R.Sized f l := by
  let C (Q : P.cells) : Q.val.Cuts f l :=
    let h := ArcCell.closed_subset (P.sub Q.val Q.property)
    Classical.choice (ArcCell.equal_cuts hl (hc.mono h) (hs.mono h) (hw _ Q.property))
  let J := Σ Q : P.cells, Fin (C Q).count
  let F (j : J) := (C j.1).piece j.2
  have hf : (range F).Finite := by
    let := P.finite.fintype
    exact finite_range F
  have hi (j : J) : (F j).labels ⊆ j.1.val.labels := (C j.1).inside j.2
  have hu : ∀ Q ∈ range F, ∀ D ∈ range F, ∀ x ∈ Q.labels, x ∈ D.labels → Q = D := by
    rintro _ ⟨⟨Q,i⟩,rfl⟩ _ ⟨⟨D,j⟩,rfl⟩ x hi' hj'
    have he : Q = D := Subtype.ext (P.unique _ Q.property _ D.property x
      (hi ⟨Q,i⟩ hi') (hi ⟨D,j⟩ hj'))
    subst D
    exact congrArg (C Q).piece ((C Q).unique hi' hj')
  have hcover (x : ℝ) (hx : x ∈ I.labels) : ∃ Q ∈ range F, x ∈ Q.labels := by
    obtain ⟨Q,hq,hx'⟩ := P.cover _ hx
    obtain ⟨i,hi'⟩ := (C ⟨Q,hq⟩).cover hx'
    exact ⟨_,⟨⟨⟨Q,hq⟩,i⟩,rfl⟩,hi'⟩
  have hsub : ∀ Q ∈ range F, Q.labels ⊆ I.labels := by
    rintro _ ⟨j,rfl⟩
    exact (hi j).trans (P.sub _ j.1.property)
  refine ⟨⟨range F,hf,hsub,hcover,hu⟩,?_,?_⟩
  · exact fun Q hq => ⟨C ⟨Q,hq⟩,fun i => ⟨⟨⟨Q,hq⟩,i⟩,rfl⟩⟩
  · rintro _ ⟨⟨Q,i⟩,rfl⟩
    exact Ico_subset_Icc_self ((C Q).size i)

end
end Flows.Anosov.Records
