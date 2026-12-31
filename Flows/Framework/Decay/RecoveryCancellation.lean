module

public import Flows.Framework.Decay.RecoveryWeights

/-! # Cancellation of the common reference in the recovery formula -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.Recovery
noncomputable section
variable {C c p a r B : ℝ} {k i : ℕ}
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F m : ℕ → ℕ → Y → ℝ}

/-- Recovery level.
For each depth integrate over the past and add the finitely
many terms at that depth. -/
def level (μ : Measure Y) (F : ℕ → ℕ → Y → ℝ) (k : ℕ) : ℝ :=
  ∑ e ∈ Finset.range (k+1), ∫ y, F k e y ∂μ

/-- Common reference cancellation.
The recovery formula with the constant test supplies total mass
zero. Subtracting each mass times a fixed reference therefore
preserves the sum of the observations. -/
theorem cancellation (hF : ∀ k e, e ≤ k → Integrable (F k e) μ)
    (hm : ∀ k e, e ≤ k → Integrable (m k e) μ)
    (hf : HasSum (level μ F) B) (hz : HasSum (level μ m) 0) (r : ℝ) :
    HasSum (level μ (fun k e y => F k e y - m k e y*r)) B := by
  have he := hf.sub (hz.mul_right r)
  rw [zero_mul,sub_zero] at he
  refine he.congr_fun fun k => ?_
  simp only [level,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp he)
  rw [integral_sub (hF k e hl) ((hm k e hl).mul_const r),integral_mul_const]

/-- Bound after cancellation.
It suffices to sum nonnegative bounds for the absolute values
of the corrected levels. -/
theorem corrected_bound (hF : ∀ k e, e ≤ k → Integrable (F k e) μ)
    (hm : ∀ k e, e ≤ k → Integrable (m k e) μ)
    (hf : HasSum (level μ F) B) (hz : HasSum (level μ m) 0)
    (r : ℝ) {U : ℕ → ℝ} (hu : Summable U)
    (he : ∀ k, |level μ (fun k e y => F k e y - m k e y*r) k| ≤ U k) :
    |B| ≤ ∑' k, U k := by
  have hs := cancellation hF hm hf hz r
  rw [← hs.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans ?_
  exact hs.summable.norm.tsum_le_tsum (fun k => by simpa using he k) hu

end
end Flows.Framework.Recovery
