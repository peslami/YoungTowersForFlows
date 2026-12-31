module

public import Flows.Framework.Profiles.TentArea

/-! # Integral of the absolute derivative of the triangular kernel -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}
open scoped Topology

/-- Slopes away from the corners.
The two nonconstant pieces have opposite derivatives of the same magnitude. -/
theorem tent_slope (r : ℝ) :
    (fun s => |deriv (tent r) s|) =ᵐ[volume]
      (Ioo (-r) r).indicator (fun _ => 1/r^2) := by
  filter_upwards [volume.ae_ne (-r),volume.ae_ne 0,volume.ae_ne r] with s hl hz hu
  by_cases h : s ∈ Ioo (-r) r
  · rw [indicator_of_mem h]
    rcases lt_or_gt_of_ne hz with hs | hs
    · have hd : HasDerivAt (tent r) (1/r^2) s := by
        apply (((hasDerivAt_id' s).const_add r).div_const (r^2)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds h.1 hs] with x hx
        rw [tent,abs_of_neg hx.2,sub_neg_eq_add,max_eq_left (by linarith [hx.1])]
      rw [hd.deriv,abs_of_nonneg (by positivity)]
    have hd : HasDerivAt (tent r) (-1/r^2) s := by
      apply (((hasDerivAt_id' s).const_sub r).div_const (r^2)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs h.2] with x hx
      rw [tent,abs_of_pos hx.1,max_eq_left (by linarith [hx.2])]
    rw [hd.deriv,neg_div,abs_neg,abs_of_nonneg (by positivity)]
  have he : r < |s| := by
    apply lt_of_not_ge
    intro e
    exact h ⟨lt_of_le_of_ne (abs_le.mp e).1 hl.symm,lt_of_le_of_ne (abs_le.mp e).2 hu⟩
  have hd : HasDerivAt (tent r) 0 s := by
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds he)] with x hx
    exact tent_zero (le_of_lt hx)
  rw [hd.deriv,abs_zero,indicator_of_notMem h]

/-- Derivative norm. The three corners are null
for Lebesgue measure and the two slopes cover total length twice the width. -/
theorem tent_derivative (hr : 0 < r) :
    Integrable (deriv (tent r)) ∧ (∫ s, |deriv (tent r) s|) = 2/r := by
  have hi : Integrable ((Ioo (-r) r).indicator (fun _ => 1/r^2)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
  constructor
  · refine (hi.congr (tent_slope r).symm).mono' (measurable_deriv _).aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => Real.norm_eq_abs _ |>.le
  rw [integral_congr_ae (tent_slope r),integral_indicator_const _ measurableSet_Ioo,
    smul_eq_mul,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]
  field_simp
  ring

end
end Flows.Framework
