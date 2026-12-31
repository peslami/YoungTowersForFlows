module

public import Flows.Anosov.Equilibrium.EquilibriumPotentialHolder
public import Flows.Anosov.Conformal.AppendixLeaf

/-! # The geometric potential and length along strong unstable arcs -/

@[expose] public section
open Set Filter Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow.Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Derivative at zero.
Read the defining derivative on the scalar expansion factor. -/
theorem factor_derivative_zero (x : M) :
    HasDerivAt (fun t => log (A.un t x)) (-potential A x) 0 := by
  obtain ⟨_,v,_,hx,_,hv⟩ := A.unstable_line x
  obtain ⟨hn,he⟩ := hv x hx
  have hm : v x ∈ A.unstable x := by
    rw [he]
    exact Submodule.mem_span_singleton_self _
  apply (potential_geometric A x (v x) hm hn).congr_of_eventuallyEq
  filter_upwards with t
  rw [A.factor_spec A.unstable_line _ _ _ hm,mul_div_cancel_right₀ _ (A.len_pos _ hn).ne']
  rfl

/-- Derivative after translation.
Apply the cocycle law on the invariant line. -/
theorem factor_derivative (x : M) (t : ℝ) :
    HasDerivAt (fun s => log (A.un s x)) (-potential A (A.act t x)) t := by
  have hh := factor_derivative_zero A (A.act t x)
  rw [← sub_self t] at hh
  have hg := (hh.comp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)).add_const
    (log (A.un t x))
  rw [mul_one] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards with s
  simp only [Function.comp_apply,un]
  rw [← log_mul (A.factor_pos A.unstable_line _ _).ne' (A.factor_pos A.unstable_line _ _).ne',
    ← A.factor_add A.unstable_line (fun s x v => (A.invariant s x v).2.mp),sub_add_cancel]

/-- Integrated potential.
The inverse expansion is the exponential weight at zero pressure. -/
theorem geometric_factor (x : M) (t : ℝ) :
    exp (A.logCost (potential A) 0 t x) = (A.un t x)⁻¹ := by
  obtain ⟨α,K,hα,hφ⟩ := potential_holder A
  have hi : Continuous (fun s => -potential A (A.act s x)) :=
    ((hφ.continuous hα.1).comp (A.joint.comp (continuous_id.prodMk continuous_const))).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => factor_derivative A x s) (hi.intervalIntegrable (0:ℝ) t)
  rw [un,un,A.factor_zero A.unstable_line,log_one,sub_zero,intervalIntegral.integral_neg] at he
  rw [logCost,mul_zero,sub_zero,Visits.total,neg_eq_iff_eq_neg.mp he,exp_neg,
    exp_log (A.factor_pos A.unstable_line _ _),un]

end Flows.Anosov.Flow.Normal
