module

public import Flows.Anosov.Equilibrium.AppendixGeometricArc

/-! # Inscribed and circumscribed intervals for terminal balls -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}

/-- Geometric weight.
Use the potential of the unstable line at pressure zero. -/
def geometricWeight (D : LeafDistance A ℝ a) (x t : ℝ) :=
  exp (A.logCost (potential A) 0 t (D.point x))

/-- Two bounds for the initial length.
Use distortion between the center and the point given by the mean value theorem. -/
theorem ArcTranslation.comparison (h : D.ArcTranslation) (ha : 0 < a)
    {α K : ℝ} (hφ : HolderControl (potential A) α K) (hα : 0 < α)
    (ht : 0 ≤ t) {x y : ℝ} (hd : D.d t x y ≤ r) :
    let L := K / (a*α) * r^α
    exp (-L) * D.geometricWeight x t * D.d t x y ≤ dist x y ∧
    dist x y ≤ exp L * D.geometricWeight x t * D.d t x y := by
  intro L
  obtain ⟨z,hz,he⟩ := h.ratio ht x y
  obtain ⟨h₁,h₂⟩ := abs_le.mp (D.cost_distortion (P := 0) hφ hα ha ht (hz.trans hd))
  have hn := dist_nonneg.trans (D.ambient t x y)
  rw [he]
  unfold geometricWeight
  rw [← exp_add,← exp_add]
  exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by unfold L; linarith)) hn,
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by unfold L; linarith)) hn⟩

/-- Size of terminal balls.
The two constants depend only on the potential, expansion rate and terminal radius. -/
theorem geometric_balls (A : Flow M) (ha : 0 < a) (hr : 0 < r) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
      ∀ D : LeafDistance A ℝ a, D.ArcTranslation → ∀ x t : ℝ, 0 ≤ t →
      closedBall x (l * D.geometricWeight x t) ⊆ (D.family (potential A) 0 r).ball (x,t) ∧
      (D.family (potential A) 0 r).ball (x,t) ⊆ ball x (L * D.geometricWeight x t) := by
  obtain ⟨α,K,hα,hφ⟩ := potential_holder A
  let B := K / (a*α) * r^α
  refine ⟨exp (-B)*r/2,exp B*r,by positivity,by positivity,?_⟩
  intro D h x t ht
  have hw : 0 < D.geometricWeight x t := exp_pos _
  constructor
  · intro y hy
    change D.d t x y < r
    by_contra! h'
    obtain ⟨e,he,_,_⟩ := h t ht
    let f (z : ℝ) := dist (e x) (e z)
    have hc : Continuous f := continuous_const.dist e.continuous
    have hm : r ∈ uIcc (f x) (f y) := by
      rw [he] at h'
      exact Icc_subset_uIcc ⟨by simpa [f] using hr.le,h'⟩
    obtain ⟨z,hz,hf⟩ := intermediate_value_uIcc hc.continuousOn hm
    have hd : D.d t x z = r := (he x z).trans hf
    have hl := (h.comparison ha hφ hα.1 ht hd.le).1
    rw [hd] at hl
    have hh := hl.trans (Real.dist_left_le_of_mem_uIcc hz)
    rw [mem_closedBall,dist_comm] at hy
    have hp : 0 < exp (-B)*D.geometricWeight x t*r := by positivity
    change exp (-B)*D.geometricWeight x t*r ≤ _ at hh
    linarith only [hh.trans hy,hp]
  intro y hy
  change D.d t x y < r at hy
  rw [mem_ball,dist_comm]
  refine (h.comparison ha hφ hα.1 ht hy.le).2.trans_lt ?_
  rw [mul_right_comm (exp B) r]
  exact mul_lt_mul_of_pos_left hy (by positivity)

end Flows.Anosov.Flow.LeafDistance
