module

public import Flows.Framework.Profiles.TentArea

/-! # Refinement under convolution on the height axis -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Height average.
Convolve with the triangular kernel at width r. -/
def tentAverage (r : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ t, tent r (s-t) * f t

/-- Local integrability suffices.
At a fixed height the kernel restricts integration to a compact interval. -/
theorem tent_product (hf : LocallyIntegrable f volume) (r s : ℝ) :
    Integrable (fun t => tent r (s-t) * f t) := by
  have hc : Continuous (fun t => tent r (s-t)) :=
    (continuous_tent r).comp (continuous_const.sub continuous_id)
  apply ((hf.continuous_mul hc).integrableOn_isCompact
    (isCompact_Icc (a := s-r) (b := s+r))).integrable_of_forall_notMem_eq_zero
  intro t ht
  have he : r ≤ |s-t| := by
    by_contra! h
    rw [abs_lt] at h
    exact ht ⟨by linarith,by linarith⟩
  rw [tent_zero he,zero_mul]

/-- Average at double width.
The two outer terms are translates in opposite directions. -/
theorem average_refinement (hf : LocallyIntegrable f volume) (hr : 0 < r) (s : ℝ) :
    4*tentAverage (2*r) f s =
      2*tentAverage r f s + tentAverage r f (s-r) + tentAverage r f (s+r) := by
  let w (a t : ℝ) := tent r (a-t) * f t
  have hi (a) : Integrable (w a) := tent_product hf r a
  have h₂ : Integrable (fun t => 2*w s t + w (s-r) t) :=
    ((hi s).const_mul 2).add (hi (s-r))
  unfold tentAverage
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((hi s).const_mul 2) (hi (s-r)),
    ← integral_add h₂ (hi (s+r))]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only [w]
  rw [← mul_assoc,tent_refinement hr,show s-t-r = s-r-t by ring,show s-t+r = s+r-t by ring]
  ring

/-- Average of the quarter difference.
Translate the integration variable in the second term. -/
theorem average_quarter (hf : LocallyIntegrable f volume) (r s : ℝ) :
    tentAverage r (fun t => (1/4)*(f t - f (t+r))) s =
      (1/4)*(tentAverage r f s - tentAverage r f (s+r)) := by
  have hi := (measurePreserving_add_right volume r).integrable_comp_of_integrable
    (tent_product hf r (s+r))
  have hj : Integrable (fun t => tent r (s-t)*f (t+r)) := by
    simpa only [comp_def,show ∀ t : ℝ, s+r-(t+r) = s-t by intro t; ring] using hi
  unfold tentAverage
  rw [← integral_add_right_eq_self (fun t => tent r (s+r-t)*f t) r]
  simp only [show ∀ t : ℝ, s+r-(t+r) = s-t by intro t; ring]
  rw [← integral_sub (tent_product hf r s) hj,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; ring)

end
end Flows.Framework
