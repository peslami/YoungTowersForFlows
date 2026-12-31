module

public import Flows.Anosov.Scales.ScalesReverseRead

/-! # Obtaining paired passages -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

/-- Pairing from margins.
Track the reversed slice through the prescribed disks at both ends. -/
theorem pair_passages (P : Parameters A) (P' : Parameters A.backward)
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) :
    ∃ η > 0, ∀ l l' n (Q : Band P n l), Margins Q η → l' ≤ Q.d-Q.c →
      ∃ R : Band P' n l', Paired Q R := by
  obtain ⟨r,hr,hr',ht⟩ := end_tracks P'
  obtain ⟨η,hη,h⟩ := reverse_slice P P' hs hr
  refine ⟨η,hη,?_⟩
  intro l l' n Q hm hl
  obtain ⟨hf,hg⟩ := P.regular Q.track
  obtain ⟨α,β,ha,hb⟩ := terminal_interval hg Q.ver Q.second
  obtain ⟨γ,ζ,hc,hd⟩ := terminal_interval hf Q.hor Q.first.ge
  obtain ⟨F,hI,hJ,hp⟩ := h l n Q hm α β ha hb
  have hx := left_mem_Icc.mpr Q.hor.le
  have hy := left_mem_Icc.mpr Q.ver.le
  have hu := hs _ (Q.track.2.1 n le_rfl)
  have hv := hs _ Q.member
  have hz : ((exchange (Q.S.W n)).b (F.point F.x₀ F.y₀)).2 = 0 := by
    rw [hp]
    exact (core_disk (U := exchange (Q.S.W n)) (hm.vertical (mem_image_of_mem _ hy))
      (hm.horizontal (mem_image_of_mem _ hx))).2
  have hn : A.backward.act n (F.point F.x₀ F.y₀) ∈ (exchange Q.U).core := by
    rw [hp]
    exact (hm.returned hx hy).1
  have he : n = 0 → exchange Q.U = exchange (Q.S.W n) := by
    intro hn
    subst n
    rw [Q.track.1]
  obtain ⟨S,hS,hW,_⟩ := ht _ hu _ hv n F hz hn he
  exact hm.paired_at hS hW hI hJ ha hb hc hd hl

end Flows.Anosov.Scales
