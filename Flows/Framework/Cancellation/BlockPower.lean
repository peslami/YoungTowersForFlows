module

public import Flows.Framework.Cancellation.BlockParameters

/-! # Width at the last complete block -/

@[expose] public section
open Filter Set
open scoped Topology
namespace Flows.Framework.YoungStructure.Realization
noncomputable section

/-- Power bound after all complete blocks.
At the last complete block, the initial value has acquired the
factor `r^δ`. After a fall below the threshold `r^(-η+δ)`, the
growth bound controls the next step. The scale threshold is
independent of the sequence `A`. -/
theorem block_power {n : ℕ} {θ C K δ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (hθ' : θ < 1)
    (hC : 1 ≤ C) (hK : 0 ≤ K) (η : ℝ) (hδ : 0 < δ) (hd : δ < -Real.log θ / (2*n)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ A : ℕ → ℝ, A 0 ≤ K*r^(-η) →
      (∀ k, k+n ≤ ⌊Real.log (1/r)⌋₊ → A (k+n) ≤ C*A k) →
      (∀ k, k+n ≤ ⌊Real.log (1/r)⌋₊ → r^(-η+δ) ≤ A k → A (k+n) ≤ θ*A k) →
      A (n*(⌊Real.log (1/r)⌋₊ / n)) ≤ max K C * r^(-η+δ) := by
  filter_upwards [block_decay_power hn hθ hδ hd,self_mem_nhdsWithin] with r hp hr₀
  have hr : 0 < r := hr₀
  intro A hinit hg hc
  let N := ⌊Real.log (1/r)⌋₊
  have hu := block_decay (show 0 < r^(-η+δ) by positivity) hθ hθ' hC hg hc
    (N/n) (Nat.mul_div_le _ _)
  rw [max_mul_of_nonneg _ _ (show 0 ≤ r^(-η+δ) by positivity)]
  refine hu.trans (max_le_max ?_ le_rfl)
  calc
    _ ≤ θ^(N/n) * (K*r^(-η)) := mul_le_mul_of_nonneg_left hinit (by positivity)
    _ ≤ r^δ * (K*r^(-η)) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = K*r^(-η+δ) := by rw [Real.rpow_add hr]; ring

end
end Flows.Framework.YoungStructure.Realization
