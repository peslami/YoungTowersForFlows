module

public import Flows.Framework.ReturnMaps.PlaqueJacobian

/-! # Logarithmic variation of stable holonomy

Compare the residual logarithmic densities at two futures after
each successive return. The stable estimate controls large times.
Variation on each of the two unstable plaques controls early times.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.PlaqueJacobian
variable {K β : ℝ} {n : ℕ}

/-- Residual series. An exponentially decreasing
residual is the sum of its successive decrements. -/
theorem residual_sum (hβ : 0 < β) (hb : β < 1) {R : ℕ → ℝ}
    (hs : ∀ j, |R j| ≤ K * β ^ j) :
    HasSum (fun j => R j - R (j+1)) (R 0) := by
  have he (j : ℕ) : |R j - R (j+1)| ≤ 2*K * β ^ j := by
    have h := (hs (j+1)).trans (by
      rw [pow_succ,← mul_assoc]
      exact mul_le_of_le_one_right ((abs_nonneg _).trans (hs j)) hb.le :
        K * β ^ (j+1) ≤ K * β ^ j)
    rw [two_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hs j) h)
  apply (MapSection.geometric_sum hβ.le hb he).1.hasSum_iff_tendsto_nat.mpr
  have ht : Tendsto R atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hb).const_mul K)
      (fun _ => abs_nonneg _) hs
  simp only [Finset.sum_range_sub']
  simpa using (tendsto_const_nhds (x := R 0)).sub ht

/-- Variation of the holonomy density. The two
residuals correspond to two futures. Each decrement compares
logarithmic return Jacobians on the same two unstable plaques. -/
theorem holonomy_bound (hK : 0 ≤ K) (hβ : 0 < β) (hb : β < 1)
    {R S U V W Z : ℕ → ℝ}
    (hr : ∀ j, |R j| ≤ K * β ^ j) (hs : ∀ j, |S j| ≤ K * β ^ j)
    (hx : ∀ j < n, R j - R (j+1) = U j - V j)
    (hz : ∀ j < n, S j - S (j+1) = W j - Z j)
    (hu : ∀ j < n, |U j - W j| ≤ K * β ^ (n-j))
    (hv : ∀ j < n, |V j - Z j| ≤ K * β ^ (n-j)) :
    |R 0 - S 0| ≤ 2 * (4*K) * (1-β)⁻¹ * Real.sqrt β ^ n := by
  let t := fun j => R j - S j
  have ht (j) : |t j| ≤ 2*K * β ^ j := by
    rw [two_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hr j) (hs j))
  change |t 0| ≤ _
  rw [← (residual_sum hβ hb ht).tsum_eq]
  apply MapSection.split_geometric hβ hb (by positivity)
  · intro j
    have hj := (ht (j+1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hβ.le hb.le (Nat.le_succ j)) (by positivity))
    linarith only [(abs_sub (t j) (t (j+1))).trans (add_le_add (ht j) hj)]
  · intro j hj
    have he : t j - t (j+1) = (U j - W j) - (V j - Z j) := by
      dsimp [t]
      linarith only [hx j hj,hz j hj]
    rw [he]
    have hp := (abs_sub _ _).trans (add_le_add (hu j hj) (hv j hj))
    linarith only [hp,abs_nonneg ((U j - W j) - (V j - Z j))]

end Flows.Framework.PlaqueJacobian
