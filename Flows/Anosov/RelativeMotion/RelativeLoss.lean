module

public import Flows.Anosov.RelativeMotion.RelativeWeights
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Errors from finite denominators -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
variable {q δ B K D H z v t : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}

/-- Vanishing weighted sum.
Allow exponential growth slower than the inverse contraction. -/
theorem growing_sum (hq : 0 ≤ q) (hδ : 0 ≤ δ) (he : q * exp (2*δ) < 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ → ℝ, (∀ i ≤ n, j i ≤ B * exp (2*δ*i)) →
      K * q^n * (1 + ∑ i ∈ Finset.range (n+1), j i) < ε := by
  have hp : 0 ≤ q * exp (2*δ) := mul_nonneg hq (exp_pos _).le
  have hq' : q < 1 := lt_of_le_of_lt
    (le_mul_of_one_le_right hq (one_le_exp_iff.mpr (by positivity))) he
  have hh : Tendsto (fun n : ℕ => K*(q^n+B*(n*(q*exp (2*δ))^n+(q*exp (2*δ))^n)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').add
      (((tendsto_self_mul_const_pow_of_lt_one hp he).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp he)).const_mul B)).const_mul K
  filter_upwards [hh.eventually_lt_const hε] with n hn
  intro j hj
  have hb : ∑ i ∈ Finset.range (n+1), j i ≤ ((n:ℝ)+1) * (B * exp (2*δ*n)) := by
    have hm : ∀ i ∈ Finset.range (n+1), j i ≤ B * exp (2*δ*n) := by
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (hj i hi').trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hi') (by positivity))) hB)
    simpa using Finset.sum_le_sum hm
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
    (add_le_add_right hb 1) (by positivity : 0 ≤ K*q^n)).trans_eq ?_) hn
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (n:ℝ) (2*δ)]
  ring

/-- Quotient comparison.
Use both positive lower bounds for the relative lengths. -/
theorem Weight.quotient (hf : Weight J D f) (hg : Weight J D g)
    (hz : z ∈ J) (hv : v ∈ J) (hd : z < v)
    (he : dist (ell f z v) (ell g z v) ≤ H * |v-z|) :
    |t / ell f z v - t / ell g z v| ≤ |t| * H * (exp D ^ 2 / (v-z)) := by
  have hp := sub_pos.mpr hd
  have hf' := hf.increasing hz hv hd.le
  have hg' := hg.increasing hz hv hd.le
  have ha := hf.positive hz hv hd
  have hb := hg.positive hz hv hd
  rw [Real.dist_eq,abs_of_pos hp] at he
  have hH := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans he) hp
  rw [div_sub_div _ _ ha.ne' hb.ne',mul_comm (ell f z v) t,← mul_sub,abs_div,abs_mul,
    abs_of_pos (mul_pos ha hb),abs_sub_comm]
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    (by positivity) (mul_le_mul hf'.1 hg'.1 (by positivity) ha.le)).trans_eq ?_
  rw [exp_neg]
  field_simp

end Flows.Anosov.Relative
