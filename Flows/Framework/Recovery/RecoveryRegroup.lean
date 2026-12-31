module

public import Flows.Framework.Recovery.RecoveryDecay
public import Flows.Framework.Decay.WindowWeight

/-! # Absolute convergence and regrouping of recovery observations -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}
variable {v F : ℕ × ℕ → ℝ} {D x : ℝ}

/-- Cost of integrating in height.
A linear factor in the support radius leaves geometric decay
in both the additional return count and the shell index. -/
theorem support_cost (hc : 0 < c) (hq : 1 ≤ q) (N : ℕ) (p : ℕ × ℕ) :
    (q+(place N p).1) * Real.exp (-(c/2)*(q+(place N p).1)) ≤
      (4/c)*WindowIteration.kernel (c/2) p := by
  let r := q+(place N p).1
  have hl : (p.1 : ℝ)+p.2 ≤ r := by
    unfold r place
    split
    · subst p; simp; linarith
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have he : r ≤ 4/c * Real.exp (c/4*r) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [Real.add_one_le_exp (c/4*r)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  unfold WindowIteration.kernel
  rw [mul_assoc,← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  change c/4*r + -(c/2)*r ≤ _
  linarith [mul_le_mul_of_nonneg_left hl hc.le]

/-- Absolute summability before regrouping.
The pointwise piece estimate dominates the observations by
a summable product of geometric sequences. -/
theorem Parameters.absolute (h : Parameters C c A B) (hq : 1 ≤ q)
    (hv : PieceBounds v C c q B ⌈A*q⌉₊) (hd : 0 ≤ D)
    (hf : ∀ p, |F p| ≤ D*(q+(place ⌈A*q⌉₊ p).1)*v p) : Summable F := by
  have hc := h.rate
  have hC := h.constant
  have hs := (WindowIteration.kernel_sum (half_pos hc)).mul_left
    (D*(C*Real.exp c)*(4/c))
  refine Summable.of_norm_bounded hs fun p => ?_
  rw [Real.norm_eq_abs]
  let r := q+(place ⌈A*q⌉₊ p).1
  have hr : 0 ≤ r := add_nonneg (by linarith) (by positivity)
  refine (hf p).trans ((mul_le_mul_of_nonneg_left (h.piece_le hq hv p)
    (mul_nonneg hd hr)).trans ?_)
  have ht := mul_le_mul_of_nonneg_left (support_cost hc hq ⌈A*q⌉₊ p)
    (by positivity : 0 ≤ D*(C*Real.exp c))
  convert ht using 1 <;> ring

/-- Observation sum by depth.
The sum over shells at each return count and the outer
telescoping sum determine the total. Absolute convergence
allows the same total to be taken in depth order. -/
theorem Parameters.regroup (h : Parameters C c A B) (hq : 1 ≤ q)
    (hv : PieceBounds v C c q B ⌈A*q⌉₊) (hd : 0 ≤ D)
    (hf : ∀ p, |F p| ≤ D*(q+(place ⌈A*q⌉₊ p).1)*v p)
    {G : ℕ → ℝ} (hi : ∀ j, HasSum (fun i => F (j,i)) (G j)) (hg : HasSum G x) :
    HasSum (fun k => ∑ e ∈ Finset.range (k+1), grouped ⌈A*q⌉₊ 0 F k e) x := by
  have hs := h.absolute hq hv hd hf
  have he := (hs.hasSum.prod_fiberwise hi).unique hg
  exact grouped_sum _ (he ▸ hs.hasSum)

/-- Telescoping recovery.
Only convergence of the approximating means is needed.
Absolute summability of their differences follows from the
bounds on the localized pieces. -/
theorem Parameters.telescope (h : Parameters C c A B) (hq : 1 ≤ q)
    (hv : PieceBounds v C c q B ⌈A*q⌉₊) (hd : 0 ≤ D)
    (hf : ∀ p, |F p| ≤ D*(q+(place ⌈A*q⌉₊ p).1)*v p)
    {M : ℕ → ℝ} (h₀ : HasSum (fun i => F (0,i)) (M 0))
    (hi : ∀ j, HasSum (fun i => F (j+1,i)) (M (j+1) - M j))
    (hm : Tendsto M atTop (nhds x)) :
    HasSum (fun k => ∑ e ∈ Finset.range (k+1), grouped ⌈A*q⌉₊ 0 F k e) x := by
  have hs := h.absolute hq hv hd hf
  let G (j : ℕ) := ∑' i, F (j,i)
  have he : HasSum G (∑' p, F p) := hs.hasSum.prod_fiberwise
    (fun j => (hs.prod_factor j).hasSum)
  have ht := (tendsto_add_atTop_iff_nat 1).mpr he.tendsto_sum_nat
  have hu : Tendsto M atTop (nhds (∑' p, F p)) := by
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    simp only [G,Finset.sum_range_succ',h₀.tsum_eq,(hi _).tsum_eq]
    rw [Finset.sum_range_sub,sub_add_cancel]
  exact grouped_sum _ ((tendsto_nhds_unique hu hm) ▸ hs.hasSum)

end
end Flows.Framework.Recovery
