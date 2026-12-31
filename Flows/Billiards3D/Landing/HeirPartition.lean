import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Pi
import Flows.Billiards3D.Rotation.SweepScale

/-! # Smooth partition on the integer lattice -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

/-- Smooth unit translate.
Two adjacent transitions telescope when summed over integer shifts. -/
def hat (x : ℝ) := smoothTransition (x+1) - smoothTransition x

/-- Smooth nonnegative cutoff on the line. -/
theorem hat_bounds :
    ContDiff ℝ ∞ hat ∧ (∀ x, 0 ≤ hat x) ∧ ∀ x, hat x ≠ 0 → |x| < 1 := by
  refine ⟨(smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    smoothTransition.contDiff,fun x => sub_nonneg.mpr
      (smoothTransition.monotone (by linarith : x ≤ x+1)),?_⟩
  intro x hx
  unfold hat at hx
  rw [abs_lt]
  constructor
  · by_contra! h
    rw [smoothTransition.zero_of_nonpos (by linarith : x+1 ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),sub_self] at hx
    contradiction
  by_contra! h
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1),
    smoothTransition.one_of_one_le h,sub_self] at hx
  contradiction

/-- Integral of the unit translate.
The two integrals over the common interval cancel. -/
theorem hat_mass : (∫ x, hat x) = 1 := by
  have hs : Function.support hat ⊆ Ioc (-1) 1 := fun x hx =>
    let h := abs_lt.mp (hat_bounds.2.2 x hx)
    ⟨h.1,h.2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1) 1)
    (fun x hx => by_contra fun hn => hx (hs hn)),
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have hc := smoothTransition.continuous
  unfold hat
  rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => smoothTransition (x+1)) from hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,neg_add_cancel,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable _ _),← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable _ _)]
  have h₁ : (∫ x in (1:ℝ)..1+1, smoothTransition x) = ∫ _ in (1:ℝ)..1+1, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 1+1)]
    exact fun _ hx => smoothTransition.one_of_one_le hx.1
  have h₀ : (∫ x in (-1:ℝ)..0, smoothTransition x) = ∫ _ in (-1:ℝ)..0, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    exact fun _ hx => smoothTransition.zero_of_nonpos hx.2
  rw [h₀,h₁]
  simp

end Flows.Billiards3D.Front.Rotation.Partition
