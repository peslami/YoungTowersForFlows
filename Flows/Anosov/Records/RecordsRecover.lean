module

public import Flows.Anosov.Records.RecordsInverse

/-! # Recovery of the square of the scale -/

@[expose] public section
open Real Filter
noncomputable section
namespace Flows.Anosov.Records

/-- Scale identity.
Invert the power in the jump estimate. -/
theorem recover_square {d s κ : ℝ} (hd : 0 < d) (hs : 0 < s) (hk : 0 < κ) :
    d^2 * ((d/s)^κ : ℝ)^(-(2/κ)) = s^2 := by
  rw [← Real.rpow_mul (div_nonneg hd.le hs.le),mul_neg,mul_div_cancel₀ _ hk.ne',
    Real.rpow_neg (div_nonneg hd.le hs.le),Real.rpow_two]
  field_simp

/-- Weighted squares.
Recover the lower bound at the prescribed scale. -/
theorem weighted_square {I : Type} {w s : I → ℝ} {b d c κ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) (hd : 0 < d) (hk : 0 < κ)
    (hb : 0 < b) (hc : 0 < c) (h : ∀ i, 0 < s i ∧ s i ≤ d)
    (hi : Summable fun i => w i * (d/s i)^κ)
    (hu : (∑' i, w i * (d/s i)^κ) ≤ b) :
    c * b^(-(2/κ)) * d^2 ≤ ∑' i, w i * (c * s i^2) := by
  let z (i : I) := (d/s i)^κ
  have hz (i) : 1 ≤ z i := Real.one_le_rpow ((one_le_div (h i).1).mpr (h i).2) hk.le
  have hh := inverse_moment hw hs hz hb (show 0 < 2/κ by positivity) hi hu
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ c*d^2)).trans_eq ?_
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  change c*d^2*(w i*((d/s i)^κ : ℝ)^(-(2/κ))) = _
  rw [← recover_square hd (h i).1 hk]
  ring

end Flows.Anosov.Records
