module

public import Flows.Framework.Cancellation.UncoveredEnergy

/-! # Choice of the averaging length and the displacement scale -/

@[expose] public section
open Filter Set
open scoped Topology
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {η ξ C L D α : ℝ}

/-- Length of the finite average.
Choose the number of terms `N` before fixing the displacement scale.
The power of the length tends to zero because `η < 1`. -/
theorem average_length (he : η < 1) (hξ : 0 < ξ) :
    ∃ N : ℕ, 0 < N ∧ 2 * (N : ℝ)^(η-1) ≤ ξ := by
  have hu : Tendsto (fun n : ℕ => (n : ℝ)^(-(1-η))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hu.eventually (gt_mem_nhds (show 0 < ξ/2 by positivity)))).exists
  refine ⟨N,hN,?_⟩
  rw [neg_sub] at h
  linarith

/-- Relative displacement scale.
Once the exponent `η` is positive, the remaining shift costs
arbitrarily little at a sufficiently small positive scale `a`. -/
theorem average_scale (he : 0 < η) (hC : 0 ≤ C) (hξ : 0 < ξ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ min 1 ((C*(C*a))^η) ≤ ξ := by
  have hc : Continuous (fun a : ℝ => (C*C)^η * a^η) :=
    continuous_const.mul (Real.continuous_rpow_const he.le)
  have hu := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    (gt_mem_nhds (show (C*C)^η * (0 : ℝ)^η < ξ by
      rw [Real.zero_rpow he.ne',mul_zero]; exact hξ))
  have hv : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 ∧ (C*C)^η * a^η < ξ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),hu]
      with a ha ha' hs using ⟨ha,ha',hs⟩
  obtain ⟨a,ha,ha',hs⟩ := hv.exists
  refine ⟨a,ha,ha'.le,(min_le_right _ _).trans ?_⟩
  rw [← mul_assoc,Real.mul_rpow (mul_nonneg hC hC) ha.le]
  exact hs.le

/-- Uniform error outside the boxes.
Compare the exponent `-η+α/2` from the square root of the uncovered
mass with the largest allowed exponent `-η+α/4` in the lower bound
for the width envelope `M₀`. The threshold for `r` is uniform in `δ`. -/
theorem uncovered_small (hα : 0 < α) (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (η : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ δ : ℝ, δ ≤ α/4 → ∀ M₀ : ℝ, r^(-η+δ) ≤ M₀ →
      Real.sqrt (L * (C * r^α)) * (2 * (r^(-η)*(2*D))) ≤ ξ*M₀ := by
  let K := Real.sqrt (L*C) * (4*D)
  have hp := power_gap (K/ξ) (show -η+α/4 < -η+α/2 by linarith)
  filter_upwards [hp,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with r hu hr₀ hr₁
  have hr : 0 < r := hr₀
  have hr' := (show r < 1 from hr₁).le
  intro δ hδ M₀ hM
  have hb : r^(-η+α/4) ≤ M₀ :=
    (Real.rpow_le_rpow_of_exponent_ge hr hr' (add_le_add le_rfl hδ)).trans hM
  have ha : Real.sqrt (L * (C * r^α)) * (2 * (r^(-η)*(2*D))) = K * r^(-η+α/2) := by
    rw [← mul_assoc L,Real.sqrt_mul (mul_nonneg hL hC),Real.sqrt_eq_rpow (r^α),
      ← Real.rpow_mul hr.le,Real.rpow_add hr,show α*(1/2) = α/2 by ring]
    unfold K
    ring
  rw [ha]
  rw [div_mul_eq_mul_div] at hu
  have hk : 0 ≤ K := by unfold K; positivity
  have hv := hu.le.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  linarith [(div_le_iff₀ hξ).mp hv,show 0 ≤ K*r^(-η+α/2) by positivity]

end
end Flows.Framework.YoungStructure.Realization
