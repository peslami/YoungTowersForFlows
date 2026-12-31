module

public import Flows.Anosov.Passages.PassageOscillation

/-! # Recentering an orbit segment -/

@[expose] public section
open Set Filter Metric
noncomputable section
namespace Flows.Anosov.Passage.Box
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} (U : Box A)

set_option maxHeartbeats 600000 in
/-- Common shift to the reference height.
Use uniform continuity on the compact outer box and the phase space. -/
theorem center {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ U.outerBox, ∀ q ∈ U.outerBox, dist q p < δ →
      (U.b (A.act (-(U.b p).2) q)).1 = (U.b q).1 ∧
      ∀ t : ℝ, dist (A.act t q) (A.act t p) < δ →
        dist (A.act t (A.act (-(U.b p).2) q)) (A.act t (U.base p)) < ε := by
  let := A.compact
  let F : M × M → M := fun z => A.act (-(U.b z.1).2) z.2
  have hc : ContinuousOn F (U.outerBox ×ˢ univ) := by
    intro z hz
    have hh := (U.b.continuousAt hz.1.1).comp (x := z) continuousAt_fst
    exact (A.joint.continuousAt.comp (hh.snd.neg.prodMk continuousAt_snd)).continuousWithinAt
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((U.compact_outer.prod isCompact_univ).uniformContinuousOn_of_continuous hc) ε he
  have ht : ContinuousOn (fun p => (U.b p).2) U.outerBox :=
    (U.b.continuousOn.mono (show U.outerBox ⊆ U.b.source from fun _ h => h.1)).snd
  obtain ⟨a,ha,hs⟩ := Metric.uniformContinuousOn_iff.mp
    (U.compact_outer.uniformContinuousOn_of_continuous ht) U.r U.pos
  refine ⟨min a δ,lt_min ha hδ,?_⟩
  intro p hp q hq hd
  constructor
  · have hg : ((U.b q).1,(U.b q).2-(U.b p).2) ∈ U.b.target := by
      apply U.outer
      rw [mem_closedBall,Prod.dist_eq]
      refine max_le (U.in_disk hq).1 ?_
      have hm := hs q hq p hp (lt_min_iff.mp hd).1
      change dist ((U.b q).2-(U.b p).2) (0:ℝ) ≤ _
      rw [Real.dist_eq,sub_zero,← Real.dist_eq]
      exact hm.le.trans (by linarith [U.pos])
    have hh := U.at_height hq.1 hg
    rw [show (U.b q).2-(U.b p).2-(U.b q).2 = -(U.b p).2 by ring] at hh
    rw [hh,U.b.right_inv hg]
  intro t hq'
  have hb := h (x := (p,A.act t q)) ⟨hp,mem_univ _⟩ (y := (p,A.act t p))
    ⟨hp,mem_univ _⟩ (by rw [Prod.dist_eq,dist_self]; exact max_lt hδ (lt_min_iff.mp hq').2)
  rw [(U.project hp).2.1,A.add,A.add,add_comm t (-(U.b p).2)]
  simpa only [F,A.add] using hb

end Flows.Anosov.Passage.Box
