module

public import Flows.Anosov.Passages.PassageBoxes

/-! # Connecting points at either end of a passage -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} {T : ℝ}

section
open Box
variable (W : Box A)

/-- Larger closed box.
Include its boundary to retain compact endpoint estimates. -/
def Box.outerBox := W.b.source ∩ W.b ⁻¹' closedBall 0 (2*W.r)

/-- Disk membership.
Project the closed box onto the larger disk. -/
theorem Box.in_disk (hp : p ∈ W.outerBox) :
    (W.b p).1 ∈ closedBall (0:ℝ × ℝ) (2*W.r) ∧ |(W.b p).2| ≤ 2 := by
  have h : dist (W.b p) 0 ≤ 2*W.r := hp.2
  rw [Prod.dist_eq] at h
  obtain ⟨hx,ht⟩ := max_le_iff.mp h
  change dist (W.b p).2 (0:ℝ) ≤ _ at ht
  rw [Real.dist_eq,sub_zero] at ht
  exact ⟨hx,by linarith [W.size]⟩

/-- Motion to a given height.
Use the flow identity in the adapted coordinates. -/
theorem Box.at_height (hp : p ∈ W.b.source) {s : ℝ} (hs : ((W.b p).1,s) ∈ W.b.target) :
    A.act (s-(W.b p).2) p = W.b.symm ((W.b p).1,s) := by
  have he : A.act (W.b p).2 (disk W.b (W.b p).1) = p :=
    (W.adapted.2.2.2.1 _ _ (W.b.map_source hp)).symm.trans (W.b.left_inv hp)
  have h := congrArg (A.act (s-(W.b p).2)) he
  rw [A.add,sub_add_cancel] at h
  exact h.symm.trans (W.adapted.2.2.2.1 _ _ hs).symm

/-- Two bounded shifts.
Move the endpoints to a common lifted segment by shifting their heights. -/
theorem Box.shifts (hp : p ∈ W.outerBox) (hq : q ∈ W.outerBox) :
    ∃ s t : ℝ, |s| ≤ 3 ∧ |t| ≤ 3 ∧
      Plante.ShortLift A W.b (W.b p).1 (W.b q).1 0 ∧
      A.act s p = W.b.symm ((W.b p).1,0) ∧
      A.act t q = W.b.symm ((W.b q).1,A.advance W.b (W.b p).1 (W.b q).1 0) := by
  obtain ⟨hu,hs⟩ := W.in_disk hp
  obtain ⟨hv,ht⟩ := W.in_disk hq
  obtain ⟨hl,ha⟩ := W.short _ hu _ hv
  have h₀ : ((W.b p).1,(0:ℝ)) ∈ W.b.target := by
    apply W.outer
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hu (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith [W.pos])
  refine ⟨_,_,?_,?_,hl,W.at_height hp.1 h₀,W.at_height hq.1 hl.toInside.last⟩
  · rw [zero_sub,abs_neg]
    linarith
  exact (abs_sub _ _).trans (by linarith)

/-- Stable link.
Use the initial coordinates at equal unstable label. -/
theorem Box.stable (hp : p ∈ W.outerBox) (hq : q ∈ W.outerBox)
    (hx : (W.b q).1.1 = (W.b p).1.1) : Linked A T 3 p q := by
  obtain ⟨s,t,hs,ht,hl,hg,hf⟩ := W.shifts hp hq
  exact ⟨_,_,_,_,s,t,W.adapted,hl,hs,ht,Or.inl ⟨hx,hg,hf⟩⟩

/-- Unstable link.
Use the terminal coordinates at equal stable label. -/
theorem Box.unstable (hp : A.act T p ∈ W.outerBox) (hq : A.act T q ∈ W.outerBox)
    (hy : (W.b (A.act T q)).1.2 = (W.b (A.act T p)).1.2) : Linked A T 3 p q := by
  obtain ⟨s,t,hs,ht,hl,hg,hf⟩ := W.shifts hp hq
  rw [A.add s T,add_comm s T,← A.add] at hg
  rw [A.add t T,add_comm t T,← A.add] at hf
  exact ⟨_,_,_,_,s,t,W.adapted,hl,hs,ht,Or.inr ⟨hy,hg,hf⟩⟩

end
end Flows.Anosov.Passage
