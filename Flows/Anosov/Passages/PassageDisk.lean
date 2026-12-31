module

public import Flows.Anosov.Passages.PassageSliceBounds

/-! # Projection onto the initial disk -/

@[expose] public section
open Set Filter Metric
noncomputable section
namespace Flows.Anosov.Passage.Box
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} (W : Box A)

/-- Disk projection.
Return each point to height zero over the same labels. -/
def base (p : M) := disk W.b (W.b p).1

/-- Projected labels.
Compute both labels and the required time shift in the adapted chart. -/
theorem project (hp : p ∈ W.outerBox) :
    W.b (W.base p) = ((W.b p).1,0) ∧ W.base p = A.act (-(W.b p).2) p ∧
    (p ∈ W.core → W.base p ∈ W.core) := by
  have ht : ((W.b p).1,(0:ℝ)) ∈ W.b.target := by
    apply W.outer
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (W.in_disk hp).1 (by simp [W.pos.le])
  have he : W.b (W.base p) = ((W.b p).1,0) := W.b.right_inv ht
  refine ⟨he,?_,?_⟩
  · simpa only [base,disk,zero_sub] using (W.at_height hp.1 ht).symm
  intro h
  refine ⟨W.b.map_target ht,?_⟩
  change W.b (W.base p) ∈ ball 0 W.r
  rw [he,mem_ball,Prod.dist_eq]
  have hd : dist (W.b p) 0 < W.r := h.2
  rw [Prod.dist_eq] at hd
  exact max_lt (max_lt_iff.mp hd).1 (by simpa using W.pos)

set_option maxHeartbeats 600000 in
/-- Uniform comparison after projection.
Use continuity on a compact domain of initial points and translated points. -/
theorem project_close {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ W.outerBox, ∀ q ∈ W.outerBox,
      dist q p < δ → ∀ t : ℝ, dist (A.act t q) (A.act t p) < δ →
        dist (A.act t (W.base q)) (A.act t (W.base p)) < ε := by
  let := A.compact
  let F : M × M → M := fun z => A.act (-(W.b z.1).2) z.2
  have hc : ContinuousOn F (W.outerBox ×ˢ univ) := by
    intro z hz
    have hh := (W.b.continuousAt hz.1.1).comp (x := z) continuousAt_fst
    exact (A.joint.continuousAt.comp (hh.snd.neg.prodMk continuousAt_snd)).continuousWithinAt
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((W.compact_outer.prod isCompact_univ).uniformContinuousOn_of_continuous hc) ε he
  refine ⟨δ,hδ,?_⟩
  intro p hp q hq hd t ht
  have hb := h (x := (q,A.act t q)) ⟨hq,mem_univ _⟩ (y := (p,A.act t p))
    ⟨hp,mem_univ _⟩ (by rw [Prod.dist_eq]; exact max_lt hd ht)
  rw [(W.project hq).2.1,(W.project hp).2.1,A.add,A.add,
    add_comm t (-(W.b p).2),add_comm t (-(W.b q).2)]
  simpa only [F,A.add] using hb

end Flows.Anosov.Passage.Box
