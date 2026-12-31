module

public import Flows.Framework.Profiles.IntervalSquare

/-! # One-dimensional Sobolev translation estimate -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}
variable {K : ℝ}

/-- Sobolev representative on the line.
Use the locally absolutely continuous representative of a real
H¹ function. The input may differ from it on a Lebesgue null set. -/
structure SobolevLine (f : ℝ → ℝ) where
  value : ℝ → ℝ
  agrees : f =ᵐ[volume] value
  local_ac : ∀ a b, AbsolutelyContinuousOnInterval value a b
  finite : MemLp f 2 volume
  gradient : MemLp (deriv value) 2 volume

namespace SobolevLine
variable (h : SobolevLine f)

/-- Fixed-height difference.
Integrate the derivative between the two heights. -/
theorem difference (hr : 0 < r) (s : ℝ) :
    (h.value s - h.value (s+r))^2 ≤ r * ∫ v in Ioc 0 r, deriv h.value (s+v)^2 := by
  have he : (∫ v in Ioc 0 r, deriv h.value (s+v)) = h.value (s+r) - h.value s := by
    rw [← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_comp_add_left,add_zero,
      (h.local_ac s (s+r)).integral_deriv_eq_sub]
  have hi := h.gradient.integrable_sq.comp_add_left s
  have hm : Measurable (fun v => deriv h.value (s+v)) :=
    (measurable_deriv _).comp (measurable_const.add measurable_id)
  have hp := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hf := (hp.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_Icc (a := 0) (b := r))
  rw [sub_sq_comm,← he]
  exact interval_square hr (hf.mono_set Ioc_subset_Icc_self) hi.integrableOn

/-- Translation in L².
The same null set and its translate suffice for each fixed width.
The norm bound is the width times the derivative norm. -/
theorem translation (hr : 0 < r) (hk : HeightBound (deriv h.value) K) :
    HeightBound (fun s => f s - f (s+r)) (r*K) := by
  obtain ⟨hi,he⟩ := translated_square hr (measurable_deriv h.value) hk.2.1
  have hw := h.finite.sub (h.finite.comp_measurePreserving (measurePreserving_add_right volume r))
  have ht : Integrable (fun s => (f s - f (s+r))^2) := hw.integrable_sq
  refine ⟨mul_nonneg hr.le hk.1,ht,(integral_mono_ae ht (hi.const_mul r) ?_).trans ?_⟩
  · filter_upwards [h.agrees,(measurePreserving_add_right volume r).quasiMeasurePreserving.ae_eq_comp
      h.agrees] with s hs hv
    change f (s+r) = h.value (s+r) at hv
    rw [hs,hv]
    exact h.difference hr s
  rw [integral_const_mul,he,← mul_assoc,← sq,mul_pow]
  exact mul_le_mul_of_nonneg_left hk.2.2 (sq_nonneg _)

end SobolevLine

end
end Flows.Framework
