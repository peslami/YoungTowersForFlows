module

public import Flows.Framework.Cancellation.GapRecurrence

/-! # Weighted width envelope and geometric tails -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {θ b d δ K L : ℝ} {A : ℕ → ℝ} {i j start k : ℕ}

/-- For Lemma 6.4. Weighted width envelope.
Keep all widths up to the current index and discount
earlier widths by their distance from that index. -/
def widthEnvelope (θ : ℝ) (A : ℕ → ℝ) (i : ℕ) :=
  (Finset.range (i+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero i))
    (fun j => θ^(i-j) * A j)

/-- Earlier width.
Use the term of the maximum indexed by the earlier return. -/
theorem widthEnvelope_ge (θ : ℝ) (A : ℕ → ℝ) (hj : j ≤ i) :
    θ^(i-j) * A j ≤ widthEnvelope θ A i :=
  Finset.le_sup' (fun j => θ^(i-j) * A j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Current width.
The term at the current index has no discount. -/
theorem widthEnvelope_self (θ : ℝ) (A : ℕ → ℝ) (i : ℕ) :
    A i ≤ widthEnvelope θ A i := by
  simpa using widthEnvelope_ge θ A (le_refl i)

/-- Geometric tail of discounted widths.
The index of the profile after the return is one less
than the number of remaining steps before that return. -/
theorem widthEnvelope_tail (hb : 0 < b) (ht : b < θ) (hK : 0 ≤ K)
    (hs : start ≤ i) (ha : 0 ≤ A i) {E : ℕ → ℝ}
    (he : ∀ k, start ≤ k → k < i → E k ≤ K*b^k*A (i-k-1)) :
    ∑ k ∈ Finset.Ico start i, E k ≤
      (K/θ/(1-b/θ)) * (b/θ)^start * widthEnvelope θ A i := by
  have ht₀ := hb.trans ht
  have h₁ := (div_lt_one ht₀).mpr ht
  have hp := sub_pos.mpr h₁
  have hw := ha.trans (widthEnvelope_self θ A i)
  calc
    _ ≤ ∑ k ∈ Finset.Ico start i, (b/θ)^k * (K/θ*widthEnvelope θ A i) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
      have hx := widthEnvelope_ge θ A (show i-k-1 ≤ i by omega)
      rw [show i-(i-k-1) = k+1 by omega,pow_succ] at hx
      refine (he k hl hu).trans ?_
      rw [div_pow]
      field_simp
      convert mul_le_mul_of_nonneg_left hx hK using 1
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul,geom_sum_Ico h₁.ne hs,← neg_div_neg_eq,
        neg_sub,neg_sub]
      refine le_trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hp.le)
        (by positivity)) ?_
      exact le_of_eq (by ring)

/-- Absorption of endpoint growth.
Keep the growth for the extra return in the constant.
The remaining growth is absorbed into the geometric rate. -/
theorem absorb_endpoint (hb : 0 ≤ b) (hl : 0 ≤ L) (hd : d ≤ δ) (k : ℕ) :
    b^k * Real.sqrt (L * Real.exp (d*((k:ℝ)+1))) ≤
      Real.sqrt L * Real.exp (δ/2) * (b*Real.exp (δ/2))^k := by
  rw [Real.sqrt_mul hl]
  have he : Real.sqrt (Real.exp (d*((k:ℝ)+1))) ≤ Real.exp (δ/2)*Real.exp (δ/2)^k := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [← Real.exp_nat_mul,← Real.exp_add,sq,← Real.exp_add,Real.exp_le_exp]
    nlinarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (Real.sqrt_nonneg L)) (pow_nonneg hb k)).trans_eq ?_
  rw [mul_pow]
  ring

/-- Strictly contracting common rate.
The permitted growth exponent depends only on the larger
of the two decay factors. -/
theorem common_rate (hb : 0 < b) (hb' : b < 1) :
    ∃ δ θ : ℝ, 0 < δ ∧ b*Real.exp (δ/2) < θ ∧ θ < 1 := by
  have hn := Real.log_neg hb hb'
  have ht : b * Real.exp (-Real.log b / 2) < 1 := by
    calc
      _ = Real.exp (Real.log b + -Real.log b / 2) := by rw [Real.exp_add,Real.exp_log hb]
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨θ,hθ,hθ'⟩ := exists_between ht
  exact ⟨-Real.log b,θ,neg_pos.mpr hn,hθ,hθ'⟩

end
end Flows.Framework
