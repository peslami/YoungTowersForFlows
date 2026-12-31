import Flows.Billiards3D.Rectangles.DensNormalized

/-! # DensCross -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {C t : ℝ}

/-- Cancel the denominator in the exchange estimate. -/
theorem cancel {a b : ℝ} (hb : 0 < b) (hc : b ≤ C) (h : |a/b-1| ≤ t) :
    |a-b| ≤ t*C := by
  have ht := (abs_nonneg _).trans h
  rw [div_sub_one hb.ne',abs_div,abs_of_pos hb] at h
  exact ((div_le_iff₀ hb).mp h).trans (mul_le_mul_of_nonneg_left hc ht)

/-- Recover the quotient bound from the differences
at the two fixed pasts. -/
theorem quotient {a b c d : ℝ} (hC : 1 ≤ C)
    (hb : C⁻¹ ≤ b) (hc : C⁻¹ ≤ c) (hc' : c ≤ C) (hd : 0 ≤ d) (hd' : d ≤ C)
    (hy : |a-c| ≤ t) (hv : |b-d| ≤ t) :
    |a*d/(b*c)-1| ≤ (t*C+t*C)*(C*C) := by
  have hp : 0 < C := zero_lt_one.trans_le hC
  have h₁ := (inv_pos.mpr hp).trans_le hb
  have h₂ := (inv_pos.mpr hp).trans_le hc
  have h₃ := mul_pos h₁ h₂
  have ht := (abs_nonneg _).trans hy
  have hi : (b*c)⁻¹ ≤ C*C := by
    rw [← inv_inv (C*C),inv_le_inv₀ h₃ (by positivity),mul_inv]
    exact mul_le_mul hb hc (by positivity) h₁.le
  rw [div_sub_one h₃.ne',abs_div,abs_of_pos h₃,div_eq_mul_inv]
  refine mul_le_mul ?_ hi (by positivity) (by positivity)
  rw [show a*d-b*c = (a-c)*d+(d-b)*c by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_of_pos h₂,abs_sub_comm d b]
  exact add_le_add (mul_le_mul hy hd' hd ht) (mul_le_mul hv hc' h₂.le ht)

end Flows.Billiards3D.Section.Density
