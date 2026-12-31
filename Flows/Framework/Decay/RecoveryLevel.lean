module

public import Flows.Framework.Decay.RecoveryIntegral

/-! # The contribution of one recovery depth -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.Recovery
noncomputable section
variable {C c p a r B : ℝ} {k i : ℕ}
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {W : ℕ → ℝ}

/-- Corrected level estimate.
After integrating each product estimate, sum over the finite
recovery terms at this depth. The quadratic radius cost is
absorbed in the joint exponential estimate. -/
theorem level_bound (hμ : μ univ = 1) (hC : 0 < C) (hc : 0 < c)
    (ha : a ≤ c/4) (ha' : a*(C+c) ≤ c/2*Real.log 2) (hk : (k : ℝ)+1 ≤ p)
    {v : ℕ → Y → ℝ} (hv : ∀ e ≤ k, Integrable (v e) μ)
    (hn : ∀ e ≤ k, ∀ y, 0 ≤ v e y)
    (hs : (∑ e ∈ Finset.range (k+1), ∫ y, v e y ∂μ) ≤ C*Real.exp (-c*p))
    (hw : ∀ i, 0 ≤ W i) (hu : ∀ i, W i ≤ B)
    (ht : Summable fun i : ℕ => Real.exp (-a*(p+i))*W i)
    {F : ℕ → Y → ℝ} (hf : ∀ e ≤ k, Integrable (F e) μ)
    {A : ℝ} (hA : 0 ≤ A) (he : ∀ e ≤ k, ∀ y, |F e y| ≤
      A*p^2*(∑' i, coefficient C p i (v e y) * W i)) :
    |∑ e ∈ Finset.range (k+1), ∫ y, F e y ∂μ| ≤
      A*((12/c)^3*C) * ∑' i : ℕ, Real.exp (-a*(p+i))*W i := by
  let S := Finset.range (k+1)
  let G (e : ℕ) (y : Y) := ∑' i, coefficient C p i (v e y) * W i
  let U (i : ℕ) := ∑ e ∈ S, (∫ y, coefficient C p i (v e y) ∂μ) * W i
  have hl {e} (h : e ∈ S) : e ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  have hi (e) (h : e ∈ S) := integral_series hμ hC (hv e (hl h)) (hn e (hl h)) hw hu p
  have hsum : HasSum U (∑ e ∈ S, ∫ y, G e y ∂μ) :=
    hasSum_sum fun e h => (hi e h).2
  have hb (e) (h : e ∈ S) : |∫ y, F e y ∂μ| ≤ A*p^2*(∫ y, G e y ∂μ) := by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (hf e (hl h)).abs ((hi e h).1.const_mul _) (he e (hl h)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [← Finset.mul_sum,← hsum.tsum_eq,← tsum_mul_left,← tsum_mul_left]
  refine (hsum.summable.mul_left _).tsum_le_tsum ?_ (ht.mul_left _)
  intro i
  unfold U S
  rw [← Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (integrated hμ hC hc ha ha' hk hv hs i) (hw i)) hA
  simpa only [mul_assoc] using h

end
end Flows.Framework.Recovery
