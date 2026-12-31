module

public import Flows.Anosov.Conformal.AppendixWeights

/-! # Limits, quantitative tails and cocycles for weak leaves -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    {φ : M → ℝ} {α K a R P σ τ t : ℝ} {p q z : M}

variable {A}

/-- For Definition A.2. Forward limit. Pass from finite logarithmic costs to the
integral over positive times. -/
theorem Tracks.forward (h : A.Tracks p q σ a R) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (P : ℝ) :
    Tendsto (fun t => A.logCost φ P (t-σ) q - A.logCost φ P t p) atTop
      (𝓝 (A.omegaPlus φ P p q σ)) := by
  simp_rw [A.cost_difference (hφ.continuous hα)]
  have ht : Tendsto (fun t => t - σ) atTop atTop :=
    tendsto_atTop_add_const_right _ (-σ) tendsto_id
  exact (intervalIntegral_tendsto_integral_Ioi 0 (h.integrable hφ hα ha hR) ht).sub_const _

/-- Backward limit. Keeping the signed shift σ gives the
elapsed time t+σ in the reversed flow. -/
theorem Tracks.reverse (h : A.backward.Tracks p q (-σ) a R) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (P : ℝ) :
    Tendsto (fun t => -Visits.total A φ (-t-σ) q - (t+σ)*P +
      Visits.total A φ (-t) p + t*P) atTop (𝓝 (A.omegaMinus φ P p q σ)) := by
  refine (h.forward hφ hα ha hR P).congr fun t => ?_
  rw [logCost_backward, logCost_backward, sub_neg_eq_add, neg_add_rev, add_comm (-σ),
    ← sub_eq_add_neg]
  ring

/-- Uniform tail. The only dependence on the shift in the
majorant occurs through the remaining elapsed time. -/
theorem Tracks.tail (h : A.Tracks p q σ a R) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (P : ℝ) (ht : σ ≤ t) :
    |A.omegaPlus φ P p q σ - (A.logCost φ P (t-σ) q - A.logCost φ P t p)| ≤
      K * R^α * (exp (-(a*α)*(t-σ)) / (a*α)) := by
  have hr := neg_neg_of_pos (mul_pos ha hα)
  rw [omegaPlus, A.cost_difference (hφ.continuous hα),
    ← intervalIntegral.integral_Ioi_sub_Ioi (h.integrable hφ hα ha hR) (sub_nonneg.mpr ht),
    sub_sub_sub_cancel_right, sub_sub_cancel, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi hr (t-σ)).const_mul (K * R^α)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    rw [Real.norm_eq_abs]
    exact h.gap_bound hφ hα hR ((sub_nonneg.mpr ht).trans (le_of_lt hb))
  · rw [integral_const_mul, integral_exp_mul_Ioi hr, neg_div_neg_eq]

/-- Composition of tracking. Use compactness on the initial
segment where the second shift moves time below zero. -/
theorem Tracks.compose {S : ℝ} (h : A.Tracks p q σ a R) (g : A.Tracks q z τ a S)
    (ha : 0 < a) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 ≤ D ∧ A.Tracks p z (σ+τ) a D := by
  let := A.compact
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := M)).isBounded
  have hb := dist_nonneg.trans (hB (mem_univ p) (mem_univ p))
  refine ⟨S + R*exp (-a*τ) + B*exp (-a*τ), by positivity, fun b h0 => ?_⟩
  rw [add_mul]
  by_cases ht : 0 ≤ b+τ
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [show b+(σ+τ) = b+τ+σ by ring]
    refine (dist_triangle _ (A.act (b+τ) q) _).trans ((add_le_add (g b h0)
      (h (b+τ) ht)).trans_eq ?_)
    rw [mul_add, exp_add]
    ring
  · refine le_add_of_nonneg_of_le (by positivity) ((hB (mem_univ _) (mem_univ _)).trans ?_)
    rw [mul_assoc, ← exp_add]
    exact le_mul_of_one_le_right hb (Real.one_le_exp_iff.mpr (by nlinarith))

/-- Forward cocycle. Evaluate the second finite difference
at time t−σ and cancel the intermediate cost. -/
theorem Tracks.cocycle {S : ℝ} (h : A.Tracks p q σ a R) (g : A.Tracks q z τ a S)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (P : ℝ) : A.omegaPlus φ P p z (σ+τ) =
      A.omegaPlus φ P p q σ + A.omegaPlus φ P q z τ := by
  obtain ⟨D,hD,hd⟩ := h.compose g ha hR hS
  have ht : Tendsto (fun t => t - σ) atTop atTop :=
    tendsto_atTop_add_const_right _ (-σ) tendsto_id
  refine tendsto_nhds_unique (hd.forward hφ hα ha hD P) ?_
  refine ((h.forward hφ hα ha hR P).add ((g.forward hφ hα ha hS P).comp ht)).congr fun t => ?_
  simp only [comp_apply, sub_add_eq_sub_sub]
  ring

/-- Backward cocycle. Apply the forward identity with both
shifts reversed. -/
theorem Tracks.minus_cocycle {S : ℝ} (h : A.backward.Tracks p q (-σ) a R)
    (g : A.backward.Tracks q z (-τ) a S) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (P : ℝ) : A.omegaMinus φ P p z (σ+τ) =
      A.omegaMinus φ P p q σ + A.omegaMinus φ P q z τ := by
  unfold omegaMinus
  rw [neg_add]
  exact h.cocycle g hφ hα ha hR hS P

end Flows.Anosov.Flow
