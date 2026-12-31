module

public import Flows.Framework.Decay.WindowWeight

/-! # Weighted form of the one-step estimate -/

@[expose] public section
open Set Filter
namespace Flows.Framework.WindowIteration
noncomputable section
variable {Z : Type*} {f : ℕ → ℝ → Z → ℝ}
    {C a b Q D c ξ T t q d H B : ℝ}

/-- One-step comparison.
Use the one-step inequality with any summable nonnegative upper
bound for its weighted local suprema. The two indices are the
delay level and the new window index. -/
def Step (f : ℕ → ℝ → Z → ℝ) (C a b q d t : ℝ) (j : ℕ) (z : Z) : Prop :=
  ∀ U : ℕ × ℕ → ℝ, Summable U → (∀ p, 0 ≤ U p) →
    (∀ (p : ℕ × ℕ) (s : ℝ), |s-(t-d)| ≤ C*(q+p.1) →
      ∀ z', Real.exp (-a*(q+p.1+p.2)) * |f p.2 s z'| ≤ U p) →
    |f j t z| ≤ C * (∑' p, U p) + C * Real.exp (C*q-b*(t-d))

/-- Weighted one-step inequality.
Divide the geometric majorant by the current positive weight
before applying the comparison. -/
theorem Step.weighted {j : ℕ} {z : Z} (h : Step f C a b q d t j z)
    (ha : 0 < a) (hc : 0 < c) (hx : 0 < ξ) (hi : ξ * Real.log 2 ≤ a/2)
    (hr : c*C ≤ a/2) (hq : Q ≤ q) (hq' : 0 ≤ q) (hd : d ≤ D) (hd' : 0 ≤ d)
    (hf : Bound f c ξ T H) :
    weight c ξ T t j * |f j t z| ≤
      C * Real.exp (c*D-a/2*Q) * (∑' p, kernel a p) * H +
      C * Real.exp (c*min t T - ξ*Real.log 2*j + (C*q-b*(t-d))) := by
  let W := weight c ξ T t j
  let A := Real.exp (c*D-a/2*Q)
  have hw : 0 < W := Real.exp_pos _
  have hp : 0 < A := Real.exp_pos _
  have hh := hf.1
  let U (p : ℕ × ℕ) := A*H/W * kernel a p
  have hu : Summable U := (kernel_sum ha).mul_left _
  have hn (p) : 0 ≤ U p := by unfold U kernel; positivity
  have he (p : ℕ × ℕ) (s : ℝ) (hs : |s-(t-d)| ≤ C*(q+p.1)) (z' : Z) :
      Real.exp (-a*(q+p.1+p.2)) * |f p.2 s z'| ≤ U p := by
    apply le_of_mul_le_mul_left _ hw
    calc
      _ = W * Real.exp (-a*(q+p.1+p.2)) * |f p.2 s z'| := by ring
      _ ≤ A * kernel a p * weight c ξ T s p.2 * |f p.2 s z'| :=
        mul_le_mul_of_nonneg_right (transfer hc hx hi hr hq hq' hd hd' j p hs) (abs_nonneg _)
      _ ≤ A * kernel a p * H := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hf.2 _ _ _) (by unfold kernel; positivity)
      _ = W * U p := by unfold U; field_simp
  refine (mul_le_mul_of_nonneg_left (h U hu hn he) hw.le).trans_eq ?_
  have hs : ∑' p, U p = A*H/W * ∑' p, kernel a p := tsum_mul_left
  rw [hs,Real.exp_add (c*min t T - ξ*Real.log 2*j)]
  change W * _ = C*A*_ * H + C*(W*_)
  field_simp

end
end Flows.Framework.WindowIteration
