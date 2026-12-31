module

public import Flows.Anosov.Scales.ScalesNearDisk

/-! # Coverage near the target label -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U W : Box A} {T r x y : ℝ} {p : ℝ × ℝ}
variable {ε H β : ℝ} {q : ℝ × ℝ}

/-- Backward projection.
Use a bounded reverse flight near the target. -/
theorem near_backward (A : Flow M) (H : ℝ) (he : 0 < ε) :
    ∃ d > 0, ∀ T : ℝ, |T| ≤ H → ∀ a b, dist (A.act T a) b < d →
      dist (A.act (-T) b) a < ε := by
  let := A.compact
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := -H) (b := H)).prod isCompact_univ).uniformContinuousOn_of_continuous
      A.joint.continuousOn) ε he
  refine ⟨d,hd,?_⟩
  intro T ht a b hh
  have hu : -T ∈ Icc (-H) H := abs_le.mp (by rwa [abs_neg])
  have hv := h (x := (-T,b)) ⟨hu,mem_univ _⟩ (y := (-T,A.act T a)) ⟨hu,mem_univ _⟩
    (by rw [Prod.dist_eq,dist_self,dist_comm b]; exact max_lt hd hh)
  simpa only [Function.uncurry,A.add,neg_add_cancel,A.zero] using hv

/-- Lifting a label.
Compose the two coordinate projections. -/
theorem Projects.lift (h : Projects U W T p r) (hr : β ≤ r)
    {z : Coordinates} (hz : z ∈ domain A W.b U.b (-T))
    (hv : dist (flight A W.b U.b (-T) z) (p,0) < β) :
    ∃ x ∈ ball p.1 β, firstMap A U.b W.b T (p,0) x = z.1.1 := by
  let w := flight A W.b U.b (-T) z
  have hw : w ∈ ball (p,0) r := hv.trans_le hr
  have he : flight A U.b W.b T w = z := by
    have ht : A.act (-T) (W.b.symm z) ∈ U.b.source := hz.2
    change W.b (A.act T (U.b.symm (U.b (A.act (-T) (W.b.symm z))))) = z
    rw [U.b.left_inv ht,A.add,add_neg_cancel,A.zero,W.b.right_inv hz.1]
  have hi : w.1.1 ∈ ball p.1 β := by
    change dist w (p,0) < β at hv
    simp only [Prod.dist_eq,max_lt_iff] at hv
    exact hv.1.1
  have hn := congrArg Prod.fst ((h.read hw).symm.trans (congrArg Prod.fst he))
  exact ⟨w.1.1,hi,hn⟩

/-- Uniform coverage.
Pull a small target interval into the specified neighborhood. -/
theorem near_cover (P : Parameters A) (H : ℝ) (he : 0 < ε) (hb : 0 < β) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∀ U ∈ P.s, ∀ W ∈ P.s, ∀ T : ℝ, |T| ≤ H →
      ∀ p ∈ closedBall (0 : ℝ × ℝ) (2*U.r),
      ∀ q ∈ closedBall (0 : ℝ × ℝ) (2*W.r), dist (A.act T (disk U.b p)) (disk W.b q) < d →
        Projects U W T p r ∧
        (∀ z ∈ ball ((p,(0:ℝ)) : Coordinates) r, dist (flight A U.b W.b T z) (q,0) < ε) ∧
        ∀ v ∈ ball q.1 d, ∃ x ∈ ball p.1 (min β r), firstMap A U.b W.b T (p,0) x = v := by
  obtain ⟨r,hr,h₁⟩ := near_atlas P H he
  obtain ⟨a,ha,h₂⟩ := near_atlas P H (lt_min hb hr)
  obtain ⟨b,hd,h₃⟩ := near_backward A H ha
  refine ⟨min r (min a b),r,lt_min hr (lt_min ha hd),hr,?_⟩
  intro U hu W hw T hT p hp q hq hh
  obtain ⟨h₄,h₅⟩ := h₁ U hu W hw T hT p hp q hq (lt_min_iff.mp hh).1
  obtain ⟨h₆,h₇⟩ := h₂ W hw U hu (-T) (by rwa [abs_neg]) q hq p hp
    (h₃ T hT _ _ (lt_min_iff.mp (lt_min_iff.mp hh).2).2)
  refine ⟨h₄,h₅,?_⟩
  intro v hv
  have hi : ((v,q.2),(0:ℝ)) ∈ ball (q,0) a :=
    at_zero (p := q) (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv)
      (mem_ball_self ha)
  exact h₄.lift (min_le_right _ _) (h₆ hi) (h₇ _ hi)

end Flows.Anosov.Scales
