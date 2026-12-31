module

public import Flows.Anosov.Scales.ScalesReverseAtlas
public import Flows.Anosov.RelativeMotion.RelativeParameters

/-! # A finite cover with additional small disks -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage Relative Normal Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {η L : ℝ}

/-- Narrow cover.
Require sufficiently small disks near every point. -/
def Narrow (s : Finset (Passage.Box A)) (L : ℝ) :=
  ∀ p : M, ∃ W ∈ s, p ∈ W.core ∧ |(W.b p).2| < L

/-- Small disks.
Take a finite cover while retaining regularity. -/
theorem narrow_cover (he : 0 < η) (he' : η < 1)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (hL : 0 < L) :
    ∃ t : Finset (Passage.Box A), Narrow t L ∧
      ∀ W ∈ t, ∀ p ∈ W.outerBox, DiskAt A η W.b p := by
  classical
  let := A.compact
  have h (p : M) : ∃ W : Passage.Box A, p ∈ W.core ∧
      ∀ q ∈ W.outerBox, DiskAt A η W.b q ∧ |(W.b q).2| < L := by
    obtain ⟨d,hd,hp,hz,hr⟩ := disk_center p hu hs he he'.le
    have h₀ : |(d p).2| < L := by simpa [hz] using hL
    exact box_near (Q := fun b q => DiskAt A η b q ∧ |(b q).2| < L)
      hd hp hz (hr.near.and ((d.continuousAt hp).snd.abs.eventually (gt_mem_nhds h₀)))
  choose W hw hr using h
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (W p).core)
    (fun p => (W p).open_core) (fun p _ => mem_iUnion.mpr ⟨p,hw p⟩)
  refine ⟨t.image W,?_,?_⟩
  · intro p
    obtain ⟨q,hq,hm⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    have hp : p ∈ (W q).outerBox := ⟨hm.1,ball_subset_closedBall (ball_subset_ball
      (show (W q).r ≤ 2*(W q).r by linarith [(W q).pos]) hm.2)⟩
    exact ⟨W q,Finset.mem_image_of_mem W hq,hm,(hr q _ hp).2⟩
  intro V hv p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
  exact (hr q p hp).1

/-- Augmented atlas.
Keep the original disks and add a narrow cover. -/
theorem enlarged_atlas (A : Flow M) :
    ∃ (η L : ℝ) (s t : Finset (Passage.Box A)), 0 < η ∧ η < 1 ∧
      RegularLine A A.unstable A.stable η ∧ RegularLine A A.stable A.unstable η ∧
      0 < L ∧ t.Nonempty ∧ t ⊆ s ∧ (∀ U ∈ t, L ≤ U.r) ∧
      (∀ p : M, ∃ U ∈ t, p ∈ U.core) ∧ Narrow s L ∧
      ∀ W ∈ s, ∀ p ∈ W.outerBox, DiskAt A η W.b p := by
  classical
  obtain ⟨η,he,he',hu,hs,t,hn,hc,hD⟩ := disk_atlas A
  obtain ⟨V,_,hv⟩ := Finset.exists_min_image t (fun W => W.r) hn
  obtain ⟨w,hw,hd⟩ := narrow_cover he he' hu hs V.pos
  refine ⟨η,V.r,t ∪ w,t,he,he',hu,hs,V.pos,hn,Finset.subset_union_left,hv,hc,?_,?_⟩
  · intro p
    obtain ⟨W,hW,hp⟩ := hw p
    exact ⟨W,Finset.mem_union_right _ hW,hp⟩
  intro W hW
  exact (Finset.mem_union.mp hW).elim (hD W) (hd W)

/-- Parameters for a prescribed atlas.
Apply the uniform estimates to its given disks. -/
theorem parameters_for (he : 0 < η) (he' : η < 1)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (s : Finset (Passage.Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core)
    (hD : ∀ W ∈ s, ∀ p ∈ W.outerBox, DiskAt A η W.b p) :
    ∃ P : Parameters A, P.s = s ∧ P.η = η := by
  obtain ⟨m,K,hm,hK,h⟩ := constants_flight he he'.le s hn
    (fun U hU p hp => (hD U hU p hp).regular)
  obtain ⟨r,δ,D,B,θ,hr,hδ,hD',hB,hθ,hθ',hl⟩ := relative_derivatives_for s hn hc hm hK he h
  obtain ⟨L,ν,hL,hν,hw⟩ := Slice.tracked_widths s hn
  obtain ⟨H,hH,ht⟩ := all_times s hn hD hu hs he he'.le
  obtain ⟨α,C,ha,ha',hC,h₁,h₂⟩ := two_exponents hn hc hD he he'.le he
  let q := max θ (exp (-ν*α))
  have hq : 0 < q := hθ.trans_le (le_max_left _ _)
  have hq' : q < 1 := max_lt hθ'
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) ha))
  have hq'' : exp (-ν*η) ≤ q := (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ha'.le (neg_nonpos.mpr hν.le))).trans (le_max_right _ _)
  refine ⟨⟨s,r,δ,D,B,q,η,α,C,L*r,ν,H,m,K,hn,hc,hr,hδ,hD',hB,hq,hq',he,ha,ha',he',
    hC,mul_nonneg hL hr.le,hν,hq'',le_max_right _ _,hH,hm,hK,h₁,h₂,h,ht,hw r hr,?_⟩,rfl,rfl⟩
  intro U hU I hI J hJ ho y hy
  obtain ⟨⟨l,hg⟩,hex⟩ := hl U hU I hI J hJ ho y hy
  exact ⟨⟨l,hg.slower hB hθ.le (le_max_left _ _)⟩,hex⟩

/-- Two sizes in a single atlas.
Keep the original lower radius and the additional cover. -/
theorem augmented (A : Flow M) :
    ∃ (P : Parameters A) (t : Finset (Passage.Box A)) (L : ℝ), 0 < L ∧
      t ⊆ P.s ∧ (∀ U ∈ t, L ≤ U.r) ∧ (∀ p : M, ∃ U ∈ t, p ∈ U.core) ∧ Narrow P.s L := by
  obtain ⟨η,L,s,t,he,he',hu,hs,hL,hn,ht,hb,hc,hw,hD⟩ := enlarged_atlas A
  have hf (p : M) : ∃ U ∈ s, p ∈ U.core := by
    obtain ⟨U,hU,hp⟩ := hc p
    exact ⟨U,ht hU,hp⟩
  obtain ⟨P,rfl,_⟩ := parameters_for he he' hu hs s (hn.mono ht) hf hD
  exact ⟨P,t,L,hL,ht,hb,hc,hw⟩

end Flows.Anosov.Records
