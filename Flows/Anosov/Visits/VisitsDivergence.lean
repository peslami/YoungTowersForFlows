module

public import Flows.Anosov.Visits.PassageCocycle
public import Flows.Anosov.Visits.VisitsBoth

/-! # Divergence and logarithmic volume change -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Passage
variable {V : Volume M}

/-- Divergence.
Differentiate the logarithm of the absolute Jacobian at zero. -/
def divergence (h : Reference A V) (x : M) :=
  deriv (fun t => log (h.jac t x)) 0

/-- Derivative at every elapsed time.
Translate the logarithmic derivative by the cocycle identity. -/
theorem derivative_jac (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0) (t : ℝ) (x : M) :
    HasDerivAt (fun s => log (h.jac s x)) (divergence h (A.act t x)) t := by
  have hh : HasDerivAt (fun s => log (h.jac s (A.act t x))) (divergence h (A.act t x))
      (t-t) := by
    rw [sub_self]
    exact (hd _).hasDerivAt
  have hg := (hh.comp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)).add_const (log (h.jac t x))
  rw [mul_one] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards with s
  change log (h.jac s x) = log (h.jac (s-t) (A.act t x)) + log (h.jac t x)
  rw [← log_mul (h.jac_pos _ _).ne' (h.jac_pos _ _).ne',← h.jac_add,sub_add_cancel]

/-- Integral formula for volume change.
Integrate the divergence over either sign of elapsed time. -/
theorem jac_exponential (h : Reference A V)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h)) (t : ℝ) (x : M) :
    h.jac t x = exp (total A (divergence h) t x) := by
  have hi : Continuous (fun s => divergence h (A.act s x)) :=
    hc.comp (A.joint.comp (continuous_id.prodMk continuous_const))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => derivative_jac h hd s x) (hi.intervalIntegrable (0:ℝ) t)
  rw [total,he,h.jac_zero,log_one,sub_zero,exp_log (h.jac_pos _ _)]


end Flows.Anosov.Visits
