module

public import Flows.Framework.Cancellation.WidthBalance

/-! # Total return count through the last complete block -/

@[expose] public section
open Filter Set
open scoped Topology
namespace Flows.Framework.YoungStructure.Realization
noncomputable section

/-- Logarithmic return count.
The complete blocks use at most the logarithmic horizon.
Once this horizon exceeds one, it also absorbs the extra
return from rounding the initial depth `n` upwards. -/
theorem block_time {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let n := ⌈A * Real.log (1/r)⌉₊
      let i := N*(⌊Real.log (1/r)⌋₊ / N)
      1 ≤ n+i ∧ ((n+i : ℕ) : ℝ) ≤ (A+2)*Real.log (1/r) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Real.exp_pos (-1)))] with r hr₀ hr₁
  have hr : 0 < r := hr₀
  have hq : 1 < Real.log (1/r) := by
    rw [one_div,Real.log_inv]
    linarith [(Real.log_lt_iff_lt_exp hr).mpr hr₁]
  intro n i
  have hp : 0 < A * Real.log (1/r) := mul_pos hA (zero_lt_one.trans hq)
  have hn : 0 < (n : ℝ) := hp.trans_le (Nat.le_ceil _)
  have hi : (i : ℝ) ≤ Real.log (1/r) :=
    (Nat.cast_le.mpr (Nat.mul_div_le _ _)).trans (Nat.floor_le (zero_le_one.trans hq.le))
  constructor
  · have hn' : 0 < n := by exact_mod_cast hn
    omega
  rw [Nat.cast_add]
  have hu : (n : ℝ) < A * Real.log (1/r) + 1 := Nat.ceil_lt_add_one hp.le
  linarith

/-- Exponential form of the dyadic width.
The logarithmic horizon at index `j` is the initial scale parameter
`Q` plus one copy of `Real.log 2` for each subdivision. -/
theorem dyadicWidth_exp (Q : ℝ) (j : ℕ) :
    dyadicWidth Q j = Real.exp (-(Q+j*Real.log 2)) := by
  rw [dyadicWidth,neg_add_rev,Real.exp_add,Real.exp_neg ((j:ℝ)*Real.log 2),Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2),inv_pow]

/-- One scale threshold for all indices.
A statement valid at all sufficiently small positive widths
applies to every subdivision once the initial width is small enough. -/
theorem dyadicWidth_eventually {P : ℝ → Prop} (hP : ∀ᶠ r : ℝ in 𝓝[>] 0, P r) :
    ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∀ j : ℕ, P (dyadicWidth Q j) := by
  obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hP
  refine ⟨-Real.log b,?_⟩
  intro Q hQ j
  rw [dyadicWidth_exp]
  refine hu ⟨Real.exp_pos _,?_⟩
  rw [← Real.log_le_log_iff (Real.exp_pos _) hb,Real.log_exp]
  linarith [show 0 ≤ (j : ℝ) * Real.log 2 by positivity]

end
end Flows.Framework.YoungStructure.Realization
