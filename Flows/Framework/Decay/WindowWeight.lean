module

public import Flows.Framework.Plaques.CenteredEstimate

/-! # Truncated exponential weights for centered observations -/

@[expose] public section
open Set Filter
namespace Flows.Framework.WindowIteration
noncomputable section
variable {Z : Type*} {f : ℕ → ℝ → Z → ℝ}
    {C a b Q D c ξ T t q d H B : ℝ}

/-- Truncated weight. Subtract the index cost
in the exponent and truncate only the observation time. -/
def weight (c ξ T t : ℝ) (j : ℕ) : ℝ :=
  Real.exp (c * min t T - ξ * Real.log 2 * j)

/-- Uniform weighted bound. The index set can
encode the choice of plaque, unit amplitude and test. -/
def Bound (f : ℕ → ℝ → Z → ℝ) (c ξ T H : ℝ) : Prop :=
  0 ≤ H ∧ ∀ j t z, weight c ξ T t j * |f j t z| ≤ H

/-- Finite starting bound. The truncation gives a
finite majorant even before any decay is known. -/
theorem initial (hc : 0 < c) (hx : 0 < ξ) (hb : 0 < B)
    (hf : ∀ j t z, |f j t z| ≤ B) : Bound f c ξ T (Real.exp (c*T)*B) := by
  refine ⟨by positivity,fun j t z => mul_le_mul ?_ (hf j t z) (abs_nonneg _) (by positivity)⟩
  apply Real.exp_le_exp.mpr
  exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)

/-- Closing the bound. The infimum of nonnegative
majorants is itself a majorant. A contraction by one half makes
the resulting estimate independent of the initial bound. -/
theorem close (h : ∃ H, Bound f c ξ T H)
    (hs : ∀ H, Bound f c ξ T H → Bound f c ξ T (B + H/2)) :
    Bound f c ξ T (2*B) := by
  let S := {H : ℝ | Bound f c ξ T H}
  have hn : S.Nonempty := h
  have hl : BddBelow S := ⟨0,fun _ he => he.1⟩
  have hi : Bound f c ξ T (sInf S) :=
    ⟨le_csInf hn (fun _ he => he.1),fun j t z => le_csInf hn (fun _ he => he.2 j t z)⟩
  have he := csInf_le hl (show B + sInf S/2 ∈ S from hs _ hi)
  have hu : sInf S ≤ 2*B := by linarith
  exact ⟨hi.1.trans hu,fun j t z => (hi.2 j t z).trans hu⟩

/-- Geometric majorant. After absorbing the
time and index weights, half the decay remains in both indices. -/
def kernel (a : ℝ) (p : ℕ × ℕ) : ℝ :=
  Real.exp (-(a/2)*p.1) * Real.exp (-(a/2)*p.2)

/-- Summability in both indices.
Each factor has geometric ratio strictly below one. -/
theorem kernel_sum (ha : 0 < a) : Summable (kernel a) := by
  let g (k : ℕ) := Real.exp (-(a/2)*k)
  have h : Summable g := by
    have he : g = fun k : ℕ => Real.exp (-(a/2)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul,mul_comm]
    rw [he]
    exact summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (by linarith))
  have hp : 0 ≤ g := fun _ => (Real.exp_pos _).le
  exact h.mul_of_nonneg h hp hp

/-- Cost of a change of time and index. The new
time may precede zero. Only a lower bound for that time is needed. -/
theorem transfer (hc : 0 < c) (hx : 0 < ξ) (hi : ξ * Real.log 2 ≤ a/2)
    (hr : c*C ≤ a/2) (hq : Q ≤ q) (hq' : 0 ≤ q) (hd : d ≤ D) (hd' : 0 ≤ d)
    (j : ℕ) (p : ℕ × ℕ) {s : ℝ} (hs : |s-(t-d)| ≤ C*(q+p.1)) :
    weight c ξ T t j * Real.exp (-a*(q+p.1+p.2)) ≤
      Real.exp (c*D-a/2*Q) * kernel a p * weight c ξ T s p.2 := by
  have ht : min t T ≤ min s T + d + C*(q+p.1) := by
    have h₁ := (abs_le.mp hs).1
    by_cases he : s ≤ T
    · rw [min_eq_left he]
      linarith [min_le_left t T]
    rw [min_eq_right (le_of_not_ge he)]
    linarith [min_le_right t T,(abs_nonneg (s-(t-d))).trans hs]
  unfold weight kernel
  simp only [← Real.exp_add,Real.exp_le_exp]
  have ha : 0 ≤ a := by
    have : 0 < ξ * Real.log 2 := by positivity
    linarith
  linarith [mul_le_mul_of_nonneg_left ht hc.le, mul_le_mul_of_nonneg_left hd hc.le,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ q+p.1 by positivity),
    mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) p.2),
    mul_le_mul_of_nonneg_left hq ha,
    show 0 ≤ ξ * Real.log 2 * j by positivity]

end
end Flows.Framework.WindowIteration
