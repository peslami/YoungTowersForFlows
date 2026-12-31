module

public import Flows.Anosov.RelativeMotion.RelativeRemainder

/-! # Adding the terminal term -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y a b c d z G l : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Scale conversion constant.
Use the fixed lower threshold for terminal width. -/
def Parameters.scale (P : Parameters A) (l : ℝ) :=
  4 * (exp P.osc / l * exp P.osc)

/-- Sum bound constant.
Take one constant for the direct and subtracted sums. -/
def Parameters.sumBound (P : Parameters A) (G l : ℝ) :=
  max (P.termBound G * P.scale l) (max (P.direct G l) (P.discount G l))

/-- Strict positivity.
Apply positivity of the scale and the mixed term bound. -/
theorem Parameters.sumBound_pos (P : Parameters A) (G : ℝ) (hl : 0 < l) :
    0 < P.sumBound G l := by
  have h : 0 < P.termBound G := zero_lt_one.trans_le (le_max_right _ _)
  unfold sumBound scale
  exact lt_max_of_lt_left (by positivity)

/-- Adding the remainder.
Include the terminal index in the sum. -/
theorem sum_bound {F E A B C r u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hj : ∀ i, 0 ≤ j i) (h₁ : |F| ≤ A * (∑ i ∈ Finset.range n, j i) * r)
    (h₂ : |E| ≤ B * u * j n) {W : ℝ} (hw : r ≤ W * u) (ha : A * W ≤ C) (hb : B ≤ C) :
    |F+E| ≤ C * u * (∑ i ∈ Finset.range (n+1), j i) := by
  have hs := Finset.sum_nonneg (s := Finset.range n) (fun i _ => hj i)
  rw [Finset.sum_range_succ,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine h₁.trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg hA hs)).trans ?_)
    rw [show A * (∑ i ∈ Finset.range n, j i) * (W*u) =
      A*W*u*(∑ i ∈ Finset.range n, j i) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hu) hs
  exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hu) (hj _))

/-- Combination at a fixed reference point.
Use the initial width estimate for the integral. -/
theorem AtReference.combine (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (hab : uIcc a b ⊆ R.I)
    {F E B : ℝ} {k : ℕ → ℝ} (hk : ∀ i, 0 ≤ k i)
    (h₁ : |F| ≤ P.termBound G * (∑ i ∈ Finset.range n, k i) * |b-a|)
    (h₂ : |E| ≤ B * (d-c) * dist (coord S.f n b) (coord S.f n a)^P.α * k n)
    (hB : B ≤ max (P.direct G l) (P.discount G l)) :
    |F+E| ≤ P.sumBound G l * ((d-c) * dist (coord S.f n b) (coord S.f n a)^P.α) *
      (∑ i ∈ Finset.range (n+1), k i) := by
  have hr := sub_pos.mpr hw.order
  have hh := h.initial_width hw hab
  rw [mul_assoc (4 * _) (d-c)] at hh
  rw [mul_assoc B (d-c)] at h₂
  exact sum_bound (zero_le_one.trans (le_max_right _ _)) (by positivity) hk
    h₁ h₂ hh (le_max_left _ _) (hB.trans (le_max_right _ _))

end Flows.Anosov.Relative
