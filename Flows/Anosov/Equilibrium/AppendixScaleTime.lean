module

public import Flows.Anosov.Equilibrium.AppendixGeometricLength
public import Flows.Anosov.Conformal.AppendixArcs
public import Flows.Anosov.Equilibrium.IntervalMassShort

/-! # A common terminal scale for two concentric intervals -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}

/-- Time to reach a prescribed geometric weight.
Choose the time by continuity of the logarithm of unstable expansion.
The terminal ball shrinks uniformly in initial arclength. -/
theorem scale_time (D : LeafDistance A ℝ a) (ha : 0 < a)
    {l : ℝ} (hl : 0 < l) (x : ℝ)
    (hi : ∀ t : ℝ, 0 ≤ t → closedBall x (l * D.geometricWeight x t) ⊆
      (D.family (potential A) 0 1).ball (x,t))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ l) :
    ∃ t ≥ 0, l * D.geometricWeight x t = d := by
  have h0 : l * D.geometricWeight x 0 = l := by
    simp [geometricWeight,logCost,Visits.total]
  obtain ⟨T,hT,ht⟩ := contraction_time ha 1 hd
  let w := l * D.geometricWeight x T
  have hw : 0 < w := mul_pos hl (exp_pos _)
  have he : dist (x+w) x = w := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hw]
  have hb : D.d T x (x+w) < 1 := hi T hT (mem_closedBall.mpr he.le)
  have hh := (D.radius hT hb).trans ht
  rw [dist_comm,he] at hh
  have hc : Continuous (fun t => l * D.geometricWeight x t) := by
    have hlog : Continuous (fun t => log (A.un t (D.point x))) :=
      continuous_iff_continuousAt.mpr fun t => (factor_derivative A _ t).continuousAt
    have eq (t : ℝ) : D.geometricWeight x t = exp (-log (A.un t (D.point x))) := by
      rw [geometricWeight,geometric_factor,exp_neg,un,exp_log (A.factor_pos A.unstable_line _ _)]
    simp_rw [eq]
    exact continuous_const.mul (Real.continuous_exp.comp hlog.neg)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT hc.continuousOn ⟨hh.le,hd'.trans_eq h0.symm⟩
  exact ⟨t,ht.1,he⟩

/-- Two radii at one terminal time.
After fixing the fraction κ, choose a positive terminal radius
for the inner interval before the leaf, center or interval length. -/
theorem common_scale (A : Flow M) (ha : 0 < a) {κ : ℝ} (hk : 0 < κ) :
    ∃ l e : ℝ, 0 < l ∧ 0 < e ∧ e ≤ 1 ∧ ∀ D : LeafDistance A ℝ a, D.ArcTranslation →
      ∀ x d : ℝ, 0 < d → d ≤ l → ∃ t ≥ 0,
        (∀ y, dist x y ≤ d → D.d t x y < 1) ∧
        (∀ y, D.d t x y < e → dist x y < κ*d) := by
  obtain ⟨l,L,hl,_,g⟩ := geometric_balls A ha one_pos
  obtain ⟨α,K,hα,hφ⟩ := potential_holder A
  let B := K / (a*α) * (1:ℝ)^α
  let e := min 1 (κ*l/exp B)
  have he : 0 < e := by unfold e; positivity
  refine ⟨l,e,hl,he,min_le_left _ _,?_⟩
  intro D h x d hd hd'
  obtain ⟨t,ht,hg⟩ := D.scale_time ha hl x (fun t ht => (g D h x t ht).1) hd hd'
  refine ⟨t,ht,fun y hy => (g D h x t ht).1 (mem_closedBall.mpr
    ((dist_comm y x).trans_le (hy.trans_eq hg.symm))),?_⟩
  intro y hy
  have hc := (h.comparison ha hφ hα.1 ht (hy.le.trans (min_le_left _ _ : e ≤ 1))).2
  refine hc.trans_lt ?_
  have hw : 0 < D.geometricWeight x t := exp_pos _
  rw [← hg]
  calc
    _ < exp B * D.geometricWeight x t * (κ*l/exp B) :=
      mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) (by positivity)
    _ = _ := by field_simp

end Flows.Anosov.Flow.LeafDistance
