import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Slicing a single signed test in one transverse coordinate -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {l u b w : ℝ}

/-- No sign choice for the coordinate derivative is necessary. -/
theorem sheet_length {f : ℝ → ℝ} {A : Set ℝ} (hb : 0 < b)
    (hd : ∀ t ∈ Icc l u, b ≤ |deriv f t|)
    (ht : ∀ t ∈ A, t ∈ Icc l u ∧ |f t| ≤ w) :
    volume A ≤ ENNReal.ofReal (2*w/b) := by
  have hc : DifferentiableOn ℝ f (Icc l u) := fun t h =>
    (differentiableAt_of_deriv_ne_zero (abs_pos.mp (hb.trans_le (hd t h)))).differentiableWithinAt
  have hp {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (he : x < y) : y-x ≤ 2*w/b := by
    have hs := Icc_subset_Icc (ht x hx).1.1 (ht y hy).1.2
    obtain ⟨t,ht',hd'⟩ := exists_deriv_eq_slope f he (hc.continuousOn.mono hs)
      (hc.mono (Ioo_subset_Icc_self.trans hs))
    have ha := hd t (hs (Ioo_subset_Icc_self ht'))
    rw [hd',abs_div,abs_of_pos (sub_pos.mpr he)] at ha
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm,two_mul]
    exact ((le_div_iff₀ (sub_pos.mpr he)).mp ha).trans
      ((abs_sub _ _).trans (add_le_add (ht y hy).2 (ht x hx).2))
  refine (Real.volume_le_diam A).trans (Metric.ediam_le_of_forall_dist_le ?_)
  intro x hx y hy
  rw [Real.dist_eq]
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    exact hp hx hy h
  · rw [sub_self,abs_zero]
    exact div_nonneg (mul_nonneg zero_le_two ((abs_nonneg _).trans (ht x hx).2)) hb.le
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hp hy hx h

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {S : Set Y} {E : Set (Y × ℝ)} {H : Y → ℝ → ℝ}

/-- For four coordinates, take Y to be the three coordinates held fixed.
The support of the rejected set in the last coordinate is estimated exactly
on its actual sections. -/
theorem sheet_product (hb : 0 < b) (hw : 0 ≤ w)
    (hs : MeasurableSet S) (hf : ν S ≠ ∞) (he : MeasurableSet E)
    (hd : ∀ y ∈ S, ∀ t ∈ Icc l u, b ≤ |deriv (H y) t|)
    (ht : ∀ y t, (y,t) ∈ E → y ∈ S ∧ t ∈ Icc l u ∧ |H y t| ≤ w) :
    (ν.prod volume).real E ≤ ν.real S * (2*w/b) := by
  have h : ν.prod volume E ≤ ν S * ENNReal.ofReal (2*w/b) := by
    rw [Measure.prod_apply he, mul_comm, ← setLIntegral_const, ← lintegral_indicator hs]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact sheet_length hb (hd y hy) (fun t h => (ht y t h).2)
    have hy' : Prod.mk y ⁻¹' E = ∅ := eq_empty_of_forall_notMem (fun t h => hy (ht y t h).1)
    simp [hy']
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h'
  exact h'

end Flows.Billiards3D.Section.Polygon
end
