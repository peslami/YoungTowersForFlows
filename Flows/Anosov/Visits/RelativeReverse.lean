module

public import Flows.Anosov.Visits.ReverseTime
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Divergence in reversed time -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M}

/-- Reversed Jacobian.
Evaluate the original Jacobian at negative time. -/
theorem backward_jac (h : Reference A V) (g : Reference A.backward V)
    (x : M) (t : ℝ) : g.jac t x = h.jac (-t) x :=
  g.jac_eq (h.jac_spec _ _)

/-- Differentiability after reversal.
Apply the chain rule at zero. -/
theorem backward_regular (h : Reference A V) (g : Reference A.backward V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0) (x : M) :
    DifferentiableAt ℝ (fun t => log (g.jac t x)) 0 := by
  have hf : DifferentiableAt ℝ (fun t => log (h.jac t x)) (-(0:ℝ)) := by
    rw [neg_zero]
    exact hd x
  simp_rw [backward_jac h g]
  exact hf.comp (0:ℝ) (differentiableAt_id.neg)

/-- Pointwise reversal of divergence.
Negate the logarithmic derivative. -/
theorem backward_divergence (h : Reference A V) (g : Reference A.backward V) :
    divergence g = fun x => -divergence h x := by
  funext x
  simp only [divergence,backward_jac h g]
  simpa only [neg_zero] using deriv_comp_neg (fun t => log (h.jac t x)) (0:ℝ)

variable [MeasurableSpace M]

/-- Reversal of the mean divergence.
Integrate the pointwise identity against the same measure. -/
theorem backward_mean (h : Reference A V) (g : Reference A.backward V) (μ : Measure M) :
    (∫ x, divergence g x ∂μ) = -(∫ x, divergence h x ∂μ) := by
  rw [backward_divergence h g,integral_neg]

end Flows.Anosov.Relative
