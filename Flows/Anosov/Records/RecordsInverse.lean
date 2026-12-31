module

public import Flows.Anosov.Records.RecordsLongLower

/-! # An inverse power inequality -/

@[expose] public section
open Real Filter
noncomputable section
namespace Flows.Anosov.Records

/-- Supporting line.
Minorize an inverse power by its tangent. -/
theorem support_power {z b p : ℝ} (hz : 0 < z) (hb : 0 < b) (hp : 0 < p) :
    b^(-p) * ((p+1) - (p/b)*z) ≤ z^(-p) := by
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hz hb)) hp.le
  have he : (p+1) - (p/b)*z ≤ exp (log (z/b) * (-p)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [show p/b*z = z/b*p by ring]
    linarith only [h]
  rw [← Real.rpow_def_of_pos (div_pos hz hb),Real.div_rpow hz.le hb.le] at he
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hb _)).mp he

/-- Inverse moment.
Sum the tangent inequality with nonnegative weights of total mass one. -/
theorem inverse_moment {I : Type} {w z : I → ℝ} {b p : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) (hz : ∀ i, 1 ≤ z i)
    (hb : 0 < b) (hp : 0 < p) (hi : Summable fun i => w i * z i)
    (hu : (∑' i, w i * z i) ≤ b) :
    b^(-p) ≤ ∑' i, w i * (z i)^(-p) := by
  have hz' (i) : 0 < z i := zero_lt_one.trans_le (hz i)
  have tt : Summable fun i => w i * (z i)^(-p) := by
    refine hs.summable.of_nonneg_of_le
      (fun i => mul_nonneg (hw i) (Real.rpow_pos_of_pos (hz' i) _).le) ?_
    exact fun i => mul_le_of_le_one_right (hw i)
      (Real.rpow_le_one_of_one_le_of_nonpos (hz i) (neg_nonpos.mpr hp.le))
  have h := ((hs.mul_left (p+1)).sub (hi.hasSum.mul_left (p/b))).mul_left (b^(-p))
  have hm := h.tsum_eq
  have h₁ : (p/b)*(∑' i, w i * z i) ≤ p :=
    (mul_le_mul_of_nonneg_left hu (div_nonneg hp.le hb.le)).trans_eq (div_mul_cancel₀ _ hb.ne')
  refine le_trans ?_ (h.summable.tsum_le_tsum ?_ tt)
  · rw [hm]
    exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hb _).le (by linarith only [h₁])
  intro i
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (support_power (hz' i) hb hp) (hw i))
  ring

end Flows.Anosov.Records
