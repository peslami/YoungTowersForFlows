module

public import Flows.Framework.Cancellation.NearWindow

/-! # Decay over complete return blocks -/

@[expose] public section
open Filter Set
open scoped Topology
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {n N : ℕ} {R C θ δ : ℝ}

/-- Iteration above a threshold.
If the initial value in a block is below the threshold `R`, its final
value is bounded by `C*R`. Above the threshold, contraction preserves
this bound or reduces the contribution of the initial value `A 0`. -/
theorem block_decay {A : ℕ → ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) (hC : 1 ≤ C)
    (hg : ∀ k, k+n ≤ N → A (k+n) ≤ C*A k)
    (hc : ∀ k, k+n ≤ N → R ≤ A k → A (k+n) ≤ θ*A k)
    (j : ℕ) (hj : n*j ≤ N) :
    A (n*j) ≤ max (θ^j * A 0) (C*R) := by
  have hp : 0 ≤ C := zero_le_one.trans hC
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ] at hj ⊢
    rcases le_total (A (n*j)) R with h | h
    · exact (hg _ hj).trans ((mul_le_mul_of_nonneg_left h hp).trans (le_max_right _ _))
    have hu := ih ((Nat.le_add_right _ _).trans hj)
    refine (hc _ hj h).trans ((mul_le_mul_of_nonneg_left hu hθ.le).trans ?_)
    rw [mul_max_of_nonneg _ _ hθ.le,pow_succ',mul_assoc]
    exact max_le_max le_rfl (mul_le_of_le_one_left (mul_nonneg hp hR.le) hθ'.le)

/-- Time in complete blocks.
When the horizon `q` is at least twice the block length `n`, the
complete blocks account for at least half the horizon, including
the loss from rounding down to an integer. -/
theorem full_blocks_lower (hn : 0 < n) {q : ℝ} (hq : 2*(n : ℝ) ≤ q) :
    q ≤ 2*(n : ℝ)*(⌊q⌋₊ / n : ℕ) := by
  have hu : ⌊q⌋₊ + 1 ≤ (⌊q⌋₊ / n + 1)*n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have hv : (⌊q⌋₊ : ℝ) + 1 ≤ ((⌊q⌋₊ / n : ℕ) + 1 : ℝ)*n := by exact_mod_cast hu
  linarith [Nat.lt_floor_add_one q]

/-- Power bound for the block contraction.
Choose the scale `r` small enough that the logarithmic horizon
contains two blocks. Taking logarithms then gives the decay
exponent `δ` uniformly for all smaller positive scales. -/
theorem block_decay_power (hn : 0 < n) (hθ : 0 < θ) (hδ : 0 < δ)
    (hd : δ < -Real.log θ / (2*n)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, θ^(⌊Real.log (1/r)⌋₊ / n : ℕ) ≤ r^δ := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Real.exp_pos (-(2*(n : ℝ)))))] with r hr₀ hr₁
  have hr : 0 < r := hr₀
  have hs : Real.log r < -(2*(n : ℝ)) := (Real.log_lt_iff_lt_exp hr).mpr hr₁
  have hq : 2*(n : ℝ) ≤ Real.log (1/r) := by rw [one_div,Real.log_inv]; linarith
  let j := ⌊Real.log (1/r)⌋₊ / n
  have hl : Real.log (1/r) ≤ 2*(n : ℝ)*j := full_blocks_lower hn hq
  have hu := mul_le_mul_of_nonneg_left hl hδ.le
  have hv := mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity)).mp hd).le
    (Nat.cast_nonneg (α := ℝ) j)
  change θ^j ≤ r^δ
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow hr]
  rw [one_div,Real.log_inv] at hu
  linarith only [hu,hv]

end
end Flows.Framework.YoungStructure.Realization
