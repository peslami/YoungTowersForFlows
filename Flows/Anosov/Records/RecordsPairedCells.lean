module

public import Flows.Anosov.Records.RecordsCellPairs
public import Flows.Anosov.Scales.ScalesPairPassages
public import Flows.Anosov.Scales.ScalesReverseAtlas

/-! # Simultaneous forward and reverse passages -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Paired cover.
Choose forward boxes with reverses in the second atlas. -/
theorem paired_cover (A : Flow M) :
    ∃ (P : Parameters A) (P' : Parameters A.backward)
      (t : Finset (Passage.Box A)) (L : ℝ), 0 < L ∧ t ⊆ P.s ∧
      (∀ U ∈ t, L ≤ U.r) ∧ (∀ p : M, ∃ U ∈ t, p ∈ U.core) ∧
      Narrow P.s L ∧ (∀ U ∈ P.s, exchange U ∈ P'.s) := by
  obtain ⟨η,L,s,t,he,he',hu,hs,hL,hn,ht,hb,hc,hw,hD⟩ := enlarged_atlas A
  have hf (p : M) : ∃ U ∈ s, p ∈ U.core := by
    obtain ⟨U,hU,hp⟩ := hc p
    exact ⟨U,ht hU,hp⟩
  obtain ⟨v,hv,hv',β,hβ,hβ',hg,hg',hd⟩ := regular_reverse s he he'.le hf hD
  obtain ⟨U,hU⟩ := hn
  obtain ⟨P',rfl,_⟩ := parameters_for hβ hβ' hg hg' v ⟨_,hv U (ht hU)⟩ hv' hd
  obtain ⟨P,rfl,_⟩ := parameters_for he he' hu hs s ⟨_,ht hU⟩ hf hD
  exact ⟨P,P',t,L,hL,ht,hb,hc,hw,hv⟩

/-- Larger margins.
Increase the allowed margin parameter. -/
theorem wider_margins {η ε l : ℝ} {P : Parameters A} {n : ℕ} {B : Band P n l}
    (h : Margins B η) (he : η ≤ ε) : Margins B ε :=
  ⟨h.horizontal,h.vertical,fun x hx u hu => (h.narrow x hx u hu).trans_le he,
    fun y hy v hv => (h.short y hy v hv).trans_le he,h.height⟩

/-- Phased passages.
Choose uniform passage constants allowing a time shift. -/
theorem phased_pairs (T : ℝ) (P : Parameters A) (P' : Parameters A.backward) {L ε : ℝ}
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L) (he : 0 < ε) :
    ∃ δ r H : ℝ, 0 < δ ∧ 0 < r ∧ 0 < H ∧
    ∀ U ∈ P.s, L ≤ U.r → ∀ t : ℝ, |t| ≤ T → ∀ (I : ArcCell) (x y c d l : ℝ), c < d → x ∈ I.closed → y ∈ Icc c d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x δ → Icc c d ⊆ ball y δ → 2*l ≤ r →
      A.UnstableSegment (arc U x y) I.left I.right → ∀ (K : ℕ)
      (F : ArcPartitions I (fun i => travelled A (A.act t ∘ arc U x y) I.left (K*i)) l),
      ∃ R : CellPairs F P P' U c d (l/H) (d-c) K,
        ∀ n Q (hq : Q ∈ (F.atBlock n).cells), Margins (R.get n Q hq).forward ε := by
  obtain ⟨η,hη,hp⟩ := pair_passages P P' hs
  obtain ⟨δ,r,H,hδ,hr,hH,h⟩ := phased_bands P T (lt_min hη he) hn
  refine ⟨δ,r,H,hδ,hr,hH,?_⟩
  intro U hu hL t hτ I x y c d l hcd hx hy hi hj hi' hj' hl hγ K F
  have hh (n : ℕ) (Q : ArcCell) (hq : Q ∈ (F.atBlock n).cells) :
      ∃ R : CellPair P P' U c d (l/H) (d-c) (K*n) Q, Margins R.forward ε := by
    obtain ⟨B,hb,hm⟩ := h U hu hL t hτ I x y c d l hcd hx hy hi hj hi' hj' hl hγ K F n Q hq
    obtain ⟨R,hR⟩ := hp _ (d-c) _ B (wider_margins hm (min_le_left _ _))
      (by rw [hb.bottom,hb.top])
    exact ⟨⟨B,R,hb,hR⟩,wider_margins hm (min_le_right _ _)⟩
  choose R hR using hh
  exact ⟨⟨R⟩,hR⟩

/-- Paired passages.
Apply the shifted construction at zero. -/
theorem paired_cells (P : Parameters A) (P' : Parameters A.backward) {L ε : ℝ}
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L) (he : 0 < ε) :
    ∃ δ r H : ℝ, 0 < δ ∧ 0 < r ∧ 0 < H ∧
    ∀ U ∈ P.s, L ≤ U.r → ∀ (I : ArcCell) (x y c d l : ℝ), c < d → x ∈ I.closed → y ∈ Icc c d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x δ → Icc c d ⊆ ball y δ → 2*l ≤ r →
      A.UnstableSegment (arc U x y) I.left I.right → ∀ (K : ℕ)
      (F : ArcPartitions I (fun i => travelled A (arc U x y) I.left (K*i)) l),
      ∃ R : CellPairs F P P' U c d (l/H) (d-c) K,
        ∀ n Q (hq : Q ∈ (F.atBlock n).cells), Margins (R.get n Q hq).forward ε := by
  obtain ⟨δ,r,H,hδ,hr,hH,h⟩ := phased_pairs 0 P P' hs hn he
  refine ⟨δ,r,H,hδ,hr,hH,?_⟩
  intro U hu hL I x y c d l hcd hx hy hi hj hi' hj' hl hγ K F
  have ht := h U hu hL 0 (by simp) I x y c d l hcd hx hy hi hj hi' hj' hl hγ K
  rw [show A.act 0 ∘ arc U x y = arc U x y from funext fun z => A.zero _] at ht
  exact ht F

end Flows.Anosov.Records
