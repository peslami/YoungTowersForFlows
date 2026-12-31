module

public import Flows.Framework.Decay.RecoveryProduct

/-! # Summable majorants for a recovered product -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.Recovery
noncomputable section
variable {C c p a r B : ℝ} {k i : ℕ}
variable {W : ℕ → ℝ} {v : ℝ}

/-- Geometric bound at fixed depth.
The Sobolev cap alone gives a summable bound uniform in the past
for each fixed depth. -/
theorem geometric (hC : 0 < C) (hv : 0 ≤ v) (hw : ∀ i, 0 ≤ W i)
    (hu : ∀ i, W i ≤ B) (p : ℝ) (i : ℕ) :
    0 ≤ coefficient C p i v * W i ∧
    coefficient C p i v * W i ≤ (2:ℝ)⁻¹ ^ i * (C * Real.exp (C*p)) * B := by
  have he : 0 ≤ coefficient C p i v := by unfold coefficient; positivity
  exact ⟨mul_nonneg he (hw i),mul_le_mul (min_le_right _ _) (hu i) (hw i) (by positivity)⟩

/-- Pointwise summability.
The local observation bounds are uniform in the window index. -/
theorem summable (hC : 0 < C) (hv : 0 ≤ v) (hw : ∀ i, 0 ≤ W i)
    (hu : ∀ i, W i ≤ B) (p : ℝ) : Summable fun i => coefficient C p i v * W i := by
  have hs := summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  exact Summable.of_nonneg_of_le (fun i => (geometric hC hv hw hu p i).1)
    (fun i => (geometric hC hv hw hu p i).2) ((hs.mul_right _).mul_right _)

/-- Ordered comparison.
A bound on each window passes through the ordered limit without
any measurability requirements on the chosen unit amplitudes. -/
theorem compare {F : ℕ → ℝ} {x A : ℝ}
    (hf : Tendsto (fun n => ∑ i ∈ Finset.range (n+1), F i) atTop (nhds x))
    (hw : Summable W) (he : ∀ i, |F i| ≤ A * W i) :
    |x| ≤ A * ∑' i, W i := by
  apply le_of_tendsto hf.abs
  refine Eventually.of_forall fun n => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
  rw [← tsum_mul_left]
  exact (hw.mul_left A).sum_le_tsum _ (fun i _ => (abs_nonneg _).trans (he i))

end
end Flows.Framework.Recovery
