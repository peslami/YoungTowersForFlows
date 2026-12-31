module

public import Flows.Anosov.Equilibrium.AppendixCoverLength
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Expansion in arclength coordinates and the geometric cost -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}

/-- Translation in arclength coordinates.
The derivative has either sign according to the orientations on the two leaves. -/
def ArcTranslation (D : LeafDistance A ℝ a) :=
  ∀ t : ℝ, 0 ≤ t → ∃ e : ℝ ≃ₜ ℝ, (∀ x y, D.d t x y = dist (e x) (e y)) ∧
    Differentiable ℝ e ∧ (∀ x, |deriv e x| = A.un t (D.point x))

/-- Intermediate labels under a change of coordinates.
Apply the intermediate value theorem to the inverse homeomorphism. -/
theorem between_labels (e : ℝ ≃ₜ ℝ) {x y z : ℝ} (hz : z ∈ uIcc x y) :
    e z ∈ uIcc (e x) (e y) := by
  obtain ⟨w,hw,he⟩ := intermediate_value_uIcc (a := e x) (b := e y)
    e.symm.continuous.continuousOn (by simpa using hz : z ∈ uIcc (e.symm (e x)) (e.symm (e y)))
  rwa [← he,e.apply_symm_apply]

/-- Length ratio on a translated interval.
The geometric weight at one intermediate point is the initial to final length ratio. -/
theorem ArcTranslation.ratio (h : D.ArcTranslation) (ht : 0 ≤ t) (x y : ℝ) :
    ∃ z : ℝ, D.d t x z ≤ D.d t x y ∧
      dist x y = exp (A.logCost (potential A) 0 t (D.point z)) * D.d t x y := by
  obtain ⟨e,hd,hf,hg⟩ := h t ht
  have hh (u v : ℝ) (hu : u < v) :
      ∃ z ∈ uIcc u v, dist u v = exp (A.logCost (potential A) 0 t (D.point z)) *
        dist (e u) (e v) := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope e hu e.continuous.continuousOn hf.differentiableOn
    refine ⟨z,Icc_subset_uIcc (Ioo_subset_Icc_self hz),?_⟩
    have hp : 0 < A.un t (D.point z) := A.factor_pos A.unstable_line _ _
    symm
    rw [geometric_factor,inv_mul_eq_div,div_eq_iff hp.ne',mul_comm,← hg,he,abs_div,dist_comm,
      Real.dist_eq,dist_comm u,Real.dist_eq,div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hu.ne'))]
  have g : ∃ z ∈ uIcc x y, dist x y =
      exp (A.logCost (potential A) 0 t (D.point z)) * dist (e x) (e y) := by
    rcases lt_trichotomy x y with hxy|rfl|hyx
    · exact hh x y hxy
    · exact ⟨x,left_mem_uIcc,by simp⟩
    rw [uIcc_comm,dist_comm,dist_comm (e x)]
    exact hh y x hyx
  obtain ⟨z,hz,he⟩ := g
  exact ⟨z,by rw [hd,hd]; exact Real.dist_left_le_of_mem_uIcc (between_labels e hz),
    by rw [hd]; exact he⟩

end Flows.Anosov.Flow.LeafDistance
