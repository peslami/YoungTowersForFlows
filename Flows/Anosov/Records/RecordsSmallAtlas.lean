module

public import Flows.Anosov.Records.ScalesDirection

/-! # Choosing the atlas inside prescribed widths -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Normal Charts Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {η L : ℝ}

/-- Height in a box.
Test the time coordinate on the outer face. -/
theorem outer_height (W : Passage.Box A) {r : ℝ}
    (hh : ∀ q ∈ W.outerBox, |(W.b q).2| < r) : 2*W.r < r := by
  let z : Coordinates := (0,2*W.r)
  have hp := mul_pos two_pos W.pos
  have hz : z ∈ closedBall (0:Coordinates) (2*W.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le (by simpa [z] using hp.le) ?_
    change dist (2*W.r) (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  have ht := W.outer hz
  have h := hh (W.b.symm z) ⟨W.b.map_target ht,by rwa [mem_preimage,W.b.right_inv ht]⟩
  rw [W.b.right_inv ht] at h
  exact (le_abs_self _).trans_lt h

/-- Narrow boxes.
Choose a finite cover subordinate to chart widths. -/
theorem narrow_within (he : 0 < η) (he' : η < 1)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (hL : 0 < L) (ρ : Chart M → ℝ)
    (hρ : ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) :
    ∃ t : Finset (Passage.Box A), Narrow t L ∧
      ∀ W ∈ t, 2*W.r < ρ W.b ∧ ∀ p ∈ W.outerBox, DiskAt A η W.b p := by
  classical
  let := A.compact
  have h (p : M) : ∃ W : Passage.Box A, p ∈ W.core ∧
      ∀ q ∈ W.outerBox, DiskAt A η W.b q ∧ |(W.b q).2| < min L (ρ W.b) := by
    obtain ⟨d,hd,hp,hz,hr⟩ := disk_center p hu hs he he'.le
    have h₀ : |(d p).2| < min L (ρ d) := by
      simpa [hz] using lt_min hL (hρ d hd (hz ▸ d.map_source hp))
    exact box_near (Q := fun b q => DiskAt A η b q ∧ |(b q).2| < min L (ρ b))
      hd hp hz (hr.near.and ((d.continuousAt hp).snd.abs.eventually (gt_mem_nhds h₀)))
  choose W hw hr using h
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (W p).core)
    (fun p => (W p).open_core) (fun p _ => mem_iUnion.mpr ⟨p,hw p⟩)
  refine ⟨t.image W,?_,?_⟩
  · intro p
    obtain ⟨q,hq,hm⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    have hp : p ∈ (W q).outerBox := ⟨hm.1,ball_subset_closedBall (ball_subset_ball
      (show (W q).r ≤ 2*(W q).r by linarith [(W q).pos]) hm.2)⟩
    exact ⟨W q,Finset.mem_image_of_mem W hq,hm,(lt_min_iff.mp (hr q _ hp).2).1⟩
  intro V hv
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨outer_height _ fun p hp => (lt_min_iff.mp (hr q p hp).2).2,
    fun p hp => (hr q p hp).1⟩

/-- Exchange within prescribed widths.
Choose the atlas and its reverse with common regularity. -/
theorem exchanged_cover_within (A : Flow M) (ρ : Chart M → ℝ)
    (hρ : ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) :
    ∃ (P : Parameters A) (P' : Parameters A.backward)
      (t : Finset (Passage.Box A)) (L : ℝ), 0 < L ∧ t ⊆ P.s ∧
      (∀ U ∈ t, L ≤ U.r) ∧ (∀ p : M, ∃ U ∈ t, p ∈ U.core) ∧
      Narrow P.s L ∧ Exchanged P P' ∧ (∀ W ∈ P.s, 2*W.r < ρ W.b) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ U ∈ P.s, ∀ p ∈ U.outerBox, DiskAt A η U.b p := by
  classical
  let := A.connected
  obtain ⟨η,he,he',hu,hs⟩ := Normal.regular_lines A
  obtain ⟨t,ht,hD⟩ := narrow_within he he' hu hs one_pos ρ hρ
  have hc (p : M) : ∃ U ∈ t, p ∈ U.core := by
    obtain ⟨U,hU,hp,_⟩ := ht p
    exact ⟨U,hU,hp⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨V,hV,_⟩ := hc p
  obtain ⟨W,_,hW⟩ := Finset.exists_min_image t (fun U => U.r) ⟨V,hV⟩
  obtain ⟨w,hw,hD'⟩ := narrow_within he he' hu hs W.pos ρ hρ
  let s := t ∪ w
  have hsub : t ⊆ s := Finset.subset_union_left
  have hcover (x : M) : ∃ U ∈ s, x ∈ U.core := by
    obtain ⟨U,hU,hx⟩ := hc x
    exact ⟨U,hsub hU,hx⟩
  have hall (U) (hU : U ∈ s) : 2*U.r < ρ U.b ∧ ∀ q ∈ U.outerBox, DiskAt A η U.b q :=
    (Finset.mem_union.mp hU).elim (hD U) (hD' U)
  have hreg := fun U hU => (hall U hU).2
  obtain ⟨P,hP,_⟩ := parameters_for he he' hu hs s ⟨V,hsub hV⟩ hcover hreg
  obtain ⟨P',hex⟩ := exchange_parameters (P := P) he he'.le (hP.symm ▸ hreg)
  refine ⟨P,P',t,W.r,W.pos,hP.symm ▸ hsub,hW,hc,?_,hex,?_,η,he,he'.le,hP.symm ▸ hreg⟩
  · rw [hP]
    intro x
    obtain ⟨U,hU,hx⟩ := hw x
    exact ⟨U,Finset.mem_union_right _ hU,hx⟩
  rw [hP]
  exact fun U hU => (hall U hU).1

end Flows.Anosov.Records
