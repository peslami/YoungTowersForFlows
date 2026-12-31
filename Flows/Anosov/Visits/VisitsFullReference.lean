module

public import Flows.Anosov.Visits.VisitsReferenceMoment

/-! # Full reference integral -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε ρ C : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- Integrability on the reference arc.
Change the time origin separately on each neighborhood of the closed interval. -/
theorem Visit.full_reference (h : Visit χ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ l > 0, WeightBound A χ a (TerminalFamily (outer_origin U) ν
      (closedBall (0:Coordinates) (2*U.r)) δ l))
    {y : ℝ} (hy : y ∈ labels U) (t : ℝ) :
    ∃ ρ > 0, (∫⁻ u in closedBall (0:ℝ) U.r,
      weight A χ a ρ (strong (outer_origin U) ((u,y),t)) ∂ν) < ∞ := by
  let R := outer_origin U
  let l := min δ U.r
  have hl : 0 < l := lt_min hδ U.pos
  obtain ⟨ρ,C,hρ,_,hg⟩ := hw l hl
  refine ⟨ρ,hρ,compact_integral (isCompact_closedBall _ _) _ hl ?_⟩
  intro x hx
  have hi : ball x l ⊆ R.I := by
    intro u hu
    change u ∈ closedBall (0:ℝ) (2*U.r)
    rw [mem_closedBall]
    have hu' := (mem_ball.mp hu).le.trans (min_le_right _ _)
    linarith [mem_closedBall.mp hx,dist_triangle u x 0]
  let s := 0 - R.u x y
  let γ := fun u => strong R ((u,y),s)
  let ξ := arcMeasure ν (ball x l) γ
  have ha : TerminalFamily R ν (closedBall (0:Coordinates) (2*U.r)) δ l ξ := by
    refine ⟨((x,y),0),?_,ball x l,hi,measurableSet_ball,ball_subset_ball
      (min_le_left _ _),⟨x,x+l,?_,by linarith⟩,rfl⟩
    · rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
      exact max_le (max_le ((mem_closedBall.mp hx).trans (by linarith [U.pos])) (mem_closedBall.mp hy))
        (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith [U.pos])
    intro u hu
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hu.1,hu.2]
  have hc := continuous_strong R (isCompact_closedBall _ _ : IsCompact (labels U))
    Subset.rfl hy s
  have hm : AEMeasurable γ (ν.restrict (ball x l)) :=
    (hc.mono hi).aemeasurable measurableSet_ball
  have hb := h.finite_shift hm hρ.le (hg ξ ha) (t-s)
  simpa only [γ,strong,A.add,sub_add_cancel] using hb

end Flows.Anosov.Visits
