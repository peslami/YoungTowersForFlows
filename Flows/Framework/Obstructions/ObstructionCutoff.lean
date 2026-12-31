module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FunProp

/-! # A smooth height test for a prescribed pair of frequencies -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology NNReal
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section

/-- Interior height test.
The closed support stays away from both ends of every roof of height at least c. -/
structure Cutoff (χ : ℝ → ℝ) (c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ Ioo 0 c
  nonneg : ∀ s, 0 ≤ χ s
  le_one : ∀ s, χ s ≤ 1

/-- Height transform.
The initial and final height contribute with opposite signs. -/
def cutoffTransform (χ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, Complex.exp (-z * s) * χ s

variable {χ : ℝ → ℝ} {c : ℝ}

/-- Support at a nonzero value. -/
theorem Cutoff.inside (h : Cutoff χ c) {s : ℝ} (hs : χ s ≠ 0) :
    s ∈ Ioo 0 c := h.support (subset_tsupport _ hs)

/-- Uniform bound on height increments. -/
theorem Cutoff.lipschitz (h : Cutoff χ c) : ∃ K : ℝ≥0, LipschitzWith K χ :=
  h.smooth.lipschitzWith_of_hasCompactSupport h.compact (by simp)

/-- Integrability at each frequency. -/
theorem Cutoff.integrable (h : Cutoff χ c) (z : ℂ) :
    Integrable (fun s : ℝ => Complex.exp (-z * s) * χ s) := by
  have hh : HasCompactSupport (fun s => (χ s : ℂ)) := h.compact.comp_left Complex.ofReal_zero
  have hc := h.smooth.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hh.mul_left

/-- Positive real part.
Confine the test to an interval on which the real part of the exponential is positive. -/
theorem Cutoff.nonzero (h : Cutoff χ c) {z : ℂ}
    (hh : ∀ s, χ s ≠ 0 → 0 < (Complex.exp (-z * s)).re)
    {x : ℝ} (hx : χ x ≠ 0) : cutoffTransform χ z ≠ 0 := by
  have he : 0 < (cutoffTransform χ z).re := by
    change 0 < RCLike.re (∫ s : ℝ, Complex.exp (-z * s) * χ s)
    rw [← integral_re (h.integrable z)]
    change 0 < ∫ s : ℝ, (Complex.exp (-z * s) * χ s).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hc := h.smooth.continuous
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
      (by fun_prop) h.compact.mul_left
    · intro s
      by_cases hs : χ s = 0
      · simp [hs]
      exact mul_nonneg (hh s hs).le (h.nonneg s)
    · exact mul_ne_zero (hh x hx).ne' hx
  exact fun e => (by simp [e] at he : False)

/-- One test for both frequencies.
Choose the support close enough to zero for both exponential factors. -/
theorem exists_cutoff (hc : 0 < c) (z : ℂ) :
    ∃ χ : ℝ → ℝ, Cutoff χ c ∧ cutoffTransform χ z ≠ 0 ∧ cutoffTransform χ (-z) ≠ 0 := by
  have hp (u : ℂ) : ∀ᶠ s : ℝ in 𝓝 0, 0 < (Complex.exp (-u * s)).re := by
    have hh : Continuous (fun s : ℝ => (Complex.exp (-u * s)).re) := by fun_prop
    exact hh.continuousAt.eventually (lt_mem_nhds (by simp))
  obtain ⟨d, hd, he⟩ := Metric.eventually_nhds_iff.mp ((hp z).and (hp (-z)))
  let b := min d c
  have hb : 0 < b := lt_min hd hc
  let f : ContDiffBump (b/2) := ⟨b/8,b/4,by linarith,by linarith⟩
  have hs : tsupport f ⊆ Ioo 0 b := by
    rw [f.tsupport_eq]
    intro s h
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at h
    change -(b/4) ≤ s - b/2 ∧ s - b/2 ≤ b/4 at h
    exact ⟨by linarith,by linarith⟩
  have hf : Cutoff f c :=
    ⟨f.contDiff,f.hasCompactSupport,hs.trans (Ioo_subset_Ioo_right (min_le_right _ _)),
      f.nonneg',fun _ => f.le_one⟩
  have hx : f (b/2) ≠ 0 := by
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
    exact one_ne_zero
  have hh (s) (hn : f s ≠ 0) : dist s 0 < d := by
    have h := hs (subset_tsupport f hn)
    rw [Real.dist_eq,sub_zero,abs_of_pos h.1]
    exact h.2.trans_le (min_le_left _ _)
  exact ⟨f,hf,hf.nonzero (fun s hn => (he (hh s hn)).1) hx,
    hf.nonzero (fun s hn => (he (hh s hn)).2) hx⟩

end
end Flows.Framework.YoungStructure.Obstruction
