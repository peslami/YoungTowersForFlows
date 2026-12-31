module

public import Flows.Anosov.Sections.SectionMeasuredMixing
public import Flows.Anosov.Sections.SectionInitial
public import Flows.Anosov.Sections.SectionWhole

/-! # Separated rectangles at a prescribed nonperiodic center -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open scoped NNReal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}


namespace Records
/-- Small rectangles with separated whole returns.
Choose the center before the radius. Both intervals contain zero
in their interiors and satisfy the same diameter bound. -/
theorem small_whole (U : Passage.Box A)
    (hp : ∀ t, 0 < t → A.act t (disk U.b 0) ≠ disk U.b 0)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ s, MeasurePreserving (A.act s) μ μ)
    {e : ℝ} (he : 0 < e) :
    ∃ (Q : PlaqueDomain U) (I J : ArcCell),
      Q.origins.I = I.closed ∧ Q.origins.J = J.closed ∧
      0 ∈ interior I.closed ∧ 0 ∈ interior J.closed ∧
      I.closed ⊆ ball (0:ℝ) e ∧ J.closed ⊆ ball (0:ℝ) e ∧
      (∀ x z : Q.origins.I, dist x z ≤ 1) ∧
      (∀ y v : Q.origins.J, dist y v ≤ 1) ∧
      Q.origins.a = 0 ∧ Q.origins.d = 0 ∧ Q.origins.h = 0 ∧
      Q.Separated 1 ∧ (∃ ε > 0, A.TwoSided U.b Q.origins.I Q.origins.J ε) ∧
      ∃ ρ ζ K C, Q.UniformReturns m 1 ρ ζ K C := by
  have h₀ : (0:Coordinates) ∈ U.b.target :=
    U.outer (mem_closedBall_self (by linarith [U.pos]))
  obtain ⟨a,ha,h⟩ := nonreturn_rectangle U.adapted h₀ hp
  obtain ⟨b,hb,g⟩ := whole U hp hi hv
  let r := min (min a b) (min (e/3) (1/4))
  have hr : 0 < r := by unfold r; positivity
  have ⟨⟨ra,rb⟩,re,r₁⟩ : (r ≤ a ∧ r ≤ b) ∧ r ≤ e/3 ∧ r ≤ 1/4 :=
    ⟨le_min_iff.mp (min_le_left _ _),le_min_iff.mp (min_le_right _ _)⟩
  obtain ⟨l,u,d,v,hs,ht,_,hf,hg⟩ := h r hr ra
  obtain ⟨Q,hI,hJ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := g r hr rb l u d v hs ht hf hg
  have hz : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hzero : ((0,0) : ℝ × ℝ) ∈ Icc l u ×ˢ Icc d v := hs ⟨hz,hz⟩
  have i : (0:ℝ) ∈ Ioo l u := by
    have hl := (hs (a := (-r,0)) ⟨left_mem_Icc.mpr (by linarith),hz⟩).1
    have hu := (hs (a := (r,0)) ⟨right_mem_Icc.mpr (by linarith),hz⟩).1
    exact ⟨lt_of_le_of_lt hl.1 (neg_neg_of_pos hr),lt_of_lt_of_le hr hu.2⟩
  have j : (0:ℝ) ∈ Ioo d v := by
    have hd := (hs (a := (0,-r)) ⟨hz,left_mem_Icc.mpr (by linarith)⟩).2
    have hv := (hs (a := (0,r)) ⟨hz,right_mem_Icc.mpr (by linarith)⟩).2
    exact ⟨lt_of_le_of_lt hd.1 (neg_neg_of_pos hr),lt_of_lt_of_le hr hv.2⟩
  have he' : Icc (-2*r) (2*r) ⊆ ball (0:ℝ) e := by
    intro x hx
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨Q,⟨l,u,i.1.trans i.2⟩,⟨d,v,j.1.trans j.2⟩,hI,hJ,
    by rwa [ArcCell.closed,interior_Icc],by rwa [ArcCell.closed,interior_Icc],
    fun x hx => he' (ht (a := (x,0)) ⟨hx,hzero.2⟩).1,
    fun y hy => he' (ht (a := (0,y)) ⟨hzero.1,hy⟩).2,?_,?_,h₁,h₂,h₃,⟨?_,?_⟩,?_,h₇⟩
  · rw [hI]
    intro x z
    exact (le_max_left _ _).trans (square_diameter r₁
      (ht (a := (x,0)) ⟨x.property,hzero.2⟩) (ht (a := (z,0)) ⟨z.property,hzero.2⟩))
  · rw [hJ]
    intro x z
    exact (le_max_right _ _).trans (square_diameter r₁
      (ht (a := (0,x)) ⟨hzero.1,x.property⟩) (ht (a := (0,z)) ⟨hzero.1,z.property⟩))
  · rw [hI,hJ,show (1:ℝ)+2 = 3 by norm_num]
    exact h₅
  · rwa [hI,hJ]
  · rwa [hI,hJ]
