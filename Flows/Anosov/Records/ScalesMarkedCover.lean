module

public import Flows.Anosov.Records.ScalesLocalDirection

/-! # A finite cover containing a prescribed central disk -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Normal Charts Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {η L : ℝ}

/-- Central chart with prescribed width.
Choose the chart at the marked point before shrinking its outer box. -/
theorem marked_box (p : M) (he : 0 < η) (he' : η < 1)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (ρ : Chart M → ℝ)
    (hρ : ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) :
    ∃ V : Passage.Box A, disk V.b 0 = p ∧ 2*V.r < ρ V.b ∧
      ∀ q ∈ V.outerBox, DiskAt A η V.b q := by
  obtain ⟨d,hd,hp,hz,hr⟩ := disk_center p hu hs he he'.le
  have h₀ : |(d p).2| < ρ d := by simpa [hz] using hρ d hd (hz ▸ d.map_source hp)
  have h₁ : disk d 0 = p := by
    change d.symm 0 = p
    rw [← hz,d.left_inv hp]
  obtain ⟨V,hV,h⟩ := box_near
    (Q := fun b q => disk b 0 = p ∧ DiskAt A η b q ∧ |(b q).2| < ρ b) hd hp hz
    ((Filter.Eventually.of_forall fun _ => h₁).and
      (hr.near.and ((d.continuousAt hp).snd.abs.eventually (gt_mem_nhds h₀))))
  exact ⟨V,(h p (V.inner_outer (V.core_inner hV))).1,
    outer_height V (fun q hq => (h q hq).2.2),fun q hq => (h q hq).2.1⟩

/-- Prescribed center.
Keep a chart whose radius is at least the initial covering radius. -/
def Marked (P : Parameters A) (L : ℝ) (p : M) :=
  ∃ U ∈ P.s, L ≤ U.r ∧ disk U.b 0 = p

/-- Preservation of the center under reversal.
The disk of the exchanged box has the same origin. -/
theorem Marked.reverse {P : Parameters A} {P' : Parameters A.backward} {p : M}
    (hm : Marked P L p) (h : Exchanged P P') : Marked P' L p := by
  obtain ⟨U,hU,hL,hp⟩ := hm
  refine ⟨exchange U,h.1 U hU,hL,?_⟩
  change disk (reverseBox U.b) 0 = p
  rw [reverse_disk]
  exact hp

/-- Marked cover.
Include the central chart before taking the minimum radius and adding the narrow cover. -/
theorem marked_cover (A : Flow M) (p : M) (ρ : Chart M → ℝ)
    (hρ : ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) :
    ∃ (P : Parameters A) (L : ℝ), 0 < L ∧ Marked P L p ∧ InitialCover P L ∧
      Narrow P.s L ∧ (∀ W ∈ P.s, 2*W.r < ρ W.b) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ U ∈ P.s, ∀ p ∈ U.outerBox, DiskAt A η U.b p := by
  classical
  obtain ⟨η,he,he',hu,hs⟩ := Normal.regular_lines A
  obtain ⟨t,ht,hD⟩ := narrow_within he he' hu hs one_pos ρ hρ
  obtain ⟨V,hp,hV⟩ := marked_box p he he' hu hs ρ hρ
  let u := insert V t
  have hv : V ∈ u := Finset.mem_insert_self _ _
  obtain ⟨W,_,hW⟩ := Finset.exists_min_image u (fun U => U.r) ⟨V,hv⟩
  obtain ⟨w,hw,hD'⟩ := narrow_within he he' hu hs W.pos ρ hρ
  let s := u ∪ w
  have hsub : u ⊆ s := Finset.subset_union_left
  have hc (x : M) : ∃ U ∈ s, W.r ≤ U.r ∧ x ∈ U.core := by
    obtain ⟨U,hU,hx,_⟩ := ht x
    have hm : U ∈ u := Finset.mem_insert_of_mem hU
    exact ⟨U,hsub hm,hW U hm,hx⟩
  have hall (U) (hU : U ∈ s) : 2*U.r < ρ U.b ∧ ∀ q ∈ U.outerBox, DiskAt A η U.b q := by
    rcases Finset.mem_union.mp hU with h|h
    · rcases Finset.mem_insert.mp h with rfl|hh
      · exact hV
      exact hD _ hh
    exact hD' _ h
  have hcover (x : M) : ∃ U ∈ s, x ∈ U.core := by
    obtain ⟨U,hU,_,hx⟩ := hc x
    exact ⟨U,hU,hx⟩
  obtain ⟨P,hP,_⟩ := parameters_for he he' hu hs s ⟨V,hsub hv⟩ hcover
    (fun U hU => (hall U hU).2)
  refine ⟨P,W.r,W.pos,⟨V,hP.symm ▸ hsub hv,hW V hv,hp⟩,?_,?_,?_,η,he,he'.le,?_⟩
  · unfold InitialCover
    rwa [hP]
  · rw [hP]
    intro x
    obtain ⟨U,hU,hx⟩ := hw x
    exact ⟨U,Finset.mem_union_right _ hU,hx⟩
  · rw [hP]
    exact fun U hU => (hall U hU).1
  rw [hP]
  exact fun U hU => (hall U hU).2

end Flows.Anosov.Scales
