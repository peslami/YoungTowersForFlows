module

public import Flows.Anosov.Records.RecordsPhaseWidth
public import Flows.Anosov.Records.RecordsAugmented

/-! # Tracking through the open cores -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {L : ℝ}
    {s : Finset (Passage.Box A)}

/-- One step.
Land in a narrow disk with a bounded time coordinate. -/
theorem step_core (h : Narrow s L) (U : Passage.Box A) :
    ∃ δ > 0, ∀ p ∈ U.core, ∃ (W : Passage.Box A) (z : Coordinates) (r : ℝ), W ∈ s ∧
      ball z r ⊆ domain A U.b W.b 1 ∧
      (∀ q ∈ ball p δ, q ∈ U.outerBox ∧ U.b q ∈ ball z r) ∧
      ∀ q ∈ U.outerBox, U.b q ∈ ball z r →
        A.act 1 q ∈ W.core ∧ |(W.b (A.act 1 q)).2| < L := by
  let V := fun W : Passage.Box A => W.core ∩ W.b ⁻¹' {z : Coordinates | |z.2| < L}
  have hv (W : Passage.Box A) : IsOpen (V W) := by
    have he : V W = W.b.source ∩ W.b ⁻¹' (ball 0 W.r ∩ {z : Coordinates | |z.2| < L}) := by
      ext p
      exact and_assoc
    rw [he]
    exact W.b.isOpen_inter_preimage (isOpen_ball.inter
      (isOpen_lt continuous_snd.abs continuous_const))
  let D := fun W : Passage.Box A =>
    (U.b.target ∩ (A.act 1 ∘ U.b.symm) ⁻¹' V W) ∩ ball 0 (2*U.r)
  have hd (W : Passage.Box A) : IsOpen (D W) :=
    (U.b.symm.isOpen_inter_preimage ((hv W).preimage
      (A.spatial 1).continuous)).inter isOpen_ball
  have h' (p : U.inner) : ∃ (W : Passage.Box A) (r : ℝ), W ∈ s ∧ 0 < r ∧
      ball (U.b p.val) r ⊆ D W := by
    obtain ⟨W,hW,hp⟩ := h (A.act 1 p.val)
    have hm : U.b p.val ∈ D W := by
      refine ⟨⟨U.b.map_source p.property.1,?_⟩,
        closedBall_subset_ball (by linarith [U.pos] : U.r < 2*U.r) p.property.2⟩
      change A.act 1 (U.b.symm (U.b p.val)) ∈ V W
      rw [U.b.left_inv p.property.1]
      exact hp
    obtain ⟨r,hr,hs⟩ := isOpen_iff.mp (hd W) _ hm
    exact ⟨W,r,hW,hr,hs⟩
  choose W r hw hr hs using h'
  let c (p : U.inner) := U.b.source ∩ U.b ⁻¹' ball (U.b p.val) (r p)
  have ho : ∀ p, IsOpen (c p) := fun _ => U.b.isOpen_inter_preimage isOpen_ball
  have hk : U.inner ⊆ ⋃ p, c p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hp.1,mem_ball_self (x := U.b p) (hr ⟨p,hp⟩)⟩
  obtain ⟨δ,hδ,hl⟩ := lebesgue_number_lemma_of_metric U.compact_inner ho hk
  refine ⟨δ,hδ,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := hl p (U.core_inner hp)
  refine ⟨W u,U.b u.val,r u,hw u,?_,?_,?_⟩
  · intro z hz
    exact ⟨(hs u hz).1.1,(hs u hz).1.2.1.1⟩
  · intro q hq
    exact ⟨⟨(hu hq).1,ball_subset_closedBall (hs u (hu hq).2).2⟩,(hu hq).2⟩
  · intro q hq hq'
    have hm : A.act 1 (U.b.symm (U.b q)) ∈ V (W u) := (hs u hq').1.2
    rw [U.b.left_inv hq.1] at hm
    exact hm

/-- Core condition.
Specify a uniform bound on the heights at positive steps. -/
def InCores (A : Flow M) (L : ℝ) (n : ℕ) (S : Itinerary A n) :=
  ∀ q, S.follows q → ∀ i : ℕ, 0 < i → i ≤ n →
    A.act i q ∈ (S.W i).core ∧ |((S.W i).b (A.act i q)).2| < L

/-- Uniform choice of cores.
Keep nearby segments in the same chosen cores. -/
theorem covered_core (hn : s.Nonempty) (h : Narrow s L) : Covered s (InCores A L) := by
  classical
  choose d hd hh using step_core h
  obtain ⟨U₀,_,h₀⟩ := Finset.exists_min_image s d hn
  refine ⟨d U₀,hd U₀,?_⟩
  intro U hu p hp n
  let : Nonempty (Passage.Box A) := ⟨U⟩
  choose! V z r hv ho hb hf using hh
  let W : ℕ → Passage.Box A := Nat.rec U (fun i X => V X (A.act i p))
  have hw (i : ℕ) : W i ∈ s ∧ A.act i p ∈ (W i).core := by
    induction i with
    | zero => rw [Nat.cast_zero,A.zero]; exact ⟨hu,hp⟩
    | succ i ih =>
      have ha := hb (W i) _ ih.2 _ (mem_ball_self (hd (W i)))
      have hi := hf (W i) _ ih.2 _ ha.1 ha.2
      rw [A.add,add_comm (1:ℝ),← Nat.cast_succ] at hi
      exact ⟨hv (W i) _ ih.2,hi.1⟩
  let S : Itinerary A n := ⟨W,fun i => z (W i) (A.act i p),fun i => r (W i) (A.act i p),
    fun i _ => ho (W i) _ (hw i).2⟩
  refine ⟨S,rfl,fun i _ => (hw i).1,?_,?_⟩
  · intro q hq i hi hn'
    cases i with
    | zero => exact (lt_irrefl _ hi).elim
    | succ i =>
      have he := hf (W i) _ (hw i).2 _ (hq.1 i (Nat.le_of_succ_le hn')) (hq.2 i hn')
      rw [A.add,add_comm (1:ℝ),← Nat.cast_succ] at he
      exact he
  intro q hq
  have hm (i : ℕ) (hi : i ≤ n) :=
    hb (W i) _ (hw i).2 (A.act i q) ((hq i hi).trans_le (h₀ _ (hw i).1))
  exact ⟨fun i hi => (hm i hi).1,fun i hi => (hm i hi.le).2⟩

end Flows.Anosov.Records
