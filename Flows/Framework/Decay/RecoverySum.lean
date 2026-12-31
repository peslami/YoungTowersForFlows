module

public import Flows.Framework.Decay.RecoveryLevel

/-! # Summation over all recovery depths and window indices -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.Recovery
noncomputable section
variable {C c p a r B : ℝ} {k i : ℕ}
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {q : ℝ} {W : ℕ → ℕ → ℝ}

/-- Double summability.
The local suprema need only a common upper bound. The two
exponential factors are summable independently. -/
theorem double_sum (ha : 0 < a) (hw : ∀ k i, 0 ≤ W k i) (hu : ∀ k i, W k i ≤ B)
    (q : ℝ) : Summable fun p : ℕ × ℕ => Real.exp (-a*(q+p.1+p.2))*W p.1 p.2 := by
  have hs := (WindowIteration.kernel_sum (show 0 < 2*a by positivity)).mul_left
    (Real.exp (-a*q)*B)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.exp_pos _).le (hw _ _)) ?_ hs
  intro p
  refine (mul_le_mul_of_nonneg_left (hu _ _) (Real.exp_pos _).le).trans_eq ?_
  unfold WindowIteration.kernel
  rw [show -a*(q+p.1+p.2) = -a*q + (-(2*a/2)*p.1 + -(2*a/2)*p.2) by ring,
    Real.exp_add,Real.exp_add]
  ring

/-- For Lemma 9.2. Recovery sum.
First cancel the common reference using zero total mass. Apply
the integrated bound to each corrected level and combine the
two indices in an absolutely convergent sum. -/
theorem total_bound (hμ : μ univ = 1) (hC : 0 < C) (hc : 0 < c)
    (ha₀ : 0 < a) (ha : a ≤ c/4) (ha' : a*(C+c) ≤ c/2*Real.log 2) (hq : 1 ≤ q)
    {v : ℕ → ℕ → Y → ℝ} (hv : ∀ k e, e ≤ k → Integrable (v k e) μ)
    (hn : ∀ k e, e ≤ k → ∀ y, 0 ≤ v k e y)
    (hs : ∀ k, level μ v k ≤ C*Real.exp (-c*(q+k)))
    (hw : ∀ k i, 0 ≤ W k i) (hu : ∀ k i, W k i ≤ B)
    {F m : ℕ → ℕ → Y → ℝ} {x A : ℝ}
    (hF : ∀ k e, e ≤ k → Integrable (F k e) μ)
    (hm : ∀ k e, e ≤ k → Integrable (m k e) μ)
    (hf : HasSum (level μ F) x) (hz : HasSum (level μ m) 0) (r : ℝ)
    (hA : 0 ≤ A) (he : ∀ k e, e ≤ k → ∀ y, |F k e y - m k e y*r| ≤
      A*(q+k)^2*(∑' i, coefficient C (q+k) i (v k e y) * W k i)) :
    |x| ≤ A*((12/c)^3*C) *
      ∑' p : ℕ × ℕ, Real.exp (-a*(q+p.1+p.2))*W p.1 p.2 := by
  have ht := double_sum ha₀ hw hu q
  rw [ht.tsum_prod,← tsum_mul_left]
  refine corrected_bound hF hm hf hz r (ht.prod.mul_left _) ?_
  intro k
  exact level_bound hμ hC hc ha ha' (by linarith : (k : ℝ)+1 ≤ q+k)
    (hv k) (hn k) (hs k) (hw k) (hu k) (ht.prod_factor k)
    (fun e h => (hF k e h).sub ((hm k e h).mul_const r)) hA (he k)

end
end Flows.Framework.Recovery
