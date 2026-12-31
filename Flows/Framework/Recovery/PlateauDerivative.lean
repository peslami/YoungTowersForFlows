module

public import Flows.Framework.Recovery.HeightPlateau

/-! # Uniform derivative estimates for translated cutoffs -/

@[expose] public section
open MeasureTheory Set Filter Real
namespace Flows.Framework.HeightPartition
noncomputable section
open scoped Topology
variable {R s : ℝ}

/-- Bounded transition derivative.
Outside the unit interval the transition is locally constant.
On the interval use continuity of the derivative. -/
theorem transition_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ s, |deriv smoothTransition s| ≤ B := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max B 1,by positivity,fun s => ?_⟩
  by_cases hl : s < 0
  · have he : smoothTransition =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hl] with x hx using smoothTransition.zero_of_nonpos hx.le
    simp [he.deriv_eq]
  by_cases hr : 1 < s
  · have he : smoothTransition =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
      filter_upwards [lt_mem_nhds hr] with x hx using smoothTransition.one_of_one_le hx.le
    simp [he.deriv_eq]
  rw [← Real.norm_eq_abs]
  exact (hb s ⟨le_of_not_gt hl,le_of_not_gt hr⟩).trans (le_max_left _ _)

/-- Uniform central derivative.
Translation and reflection preserve the derivative bound.
The sum costs at most a factor of two. -/
theorem plateau_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ R s, |deriv (plateau R) s| ≤ B := by
  obtain ⟨B,hB,hb⟩ := transition_bound
  have hd := (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  refine ⟨B+B,by positivity,fun R s => ?_⟩
  have hl := (hd (R+1+s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add (R+1))
  have hr := (hd (R+1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub (R+1))
  have he := ((hl.add hr).sub_const 1).deriv
  unfold plateau
  simp only [Function.comp_def,Pi.add_apply,mul_one,mul_neg] at he
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hb _) (by rw [abs_neg]; exact hb _))

end
end Flows.Framework.HeightPartition
