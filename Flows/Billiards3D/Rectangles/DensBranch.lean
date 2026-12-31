import Flows.Billiards3D.Rectangles.DensAnchor

/-! # DensBranch -/

open MeasureTheory Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix
variable {X K : Type} [MeasurableSpace X] {μ : Measure X} {P : Prefix X K}
    {a : ℕ → K → X} {x u : X} {n m : ℕ}

/-- The prefix at depth n contains positive mass. -/
def live (P : Prefix X K) (μ : Measure X) (x : X) (n : ℕ) :=
  μ {u | P.key n u = P.key n x} ≠ 0

/-- Shorter. -/
theorem live.shorter (hx : P.live μ x m) (h : n ≤ m) : P.live μ x n :=
  fun he => hx (measure_mono_null (fun _ h' => P.shorter h h') he)

/-- The selected point at depth n depends only on the
prefix of that length, including for a null prefix. -/
theorem chosen_eq (P : Prefix X K) (μ : Measure X) (a : ℕ → K → X) (x₀ : X)
    (h : P.key n x = P.key n u) :
    P.chosen μ a x₀ x (n+1) = P.chosen μ a x₀ u (n+1) := by
  induction n with
  | zero => simp only [chosen,h]
  | succ n ih =>
    conv_lhs => rw [chosen]
    conv_rhs => rw [chosen]
    rw [h,ih (P.shorter (Nat.le_succ _) h)]

/-- On reaching a null prefix no later choice changes. -/
theorem fixed (h : ¬P.live μ x n) (hm : n ≤ m) (a : ℕ → K → X) (x₀ : X) :
    P.chosen μ a x₀ x (m+1) = P.chosen μ a x₀ x n := by
  have he {j : ℕ} (hj : n ≤ j) : μ {u | P.key j u = P.key j x} = 0 := by
    by_contra hu
    exact h (live.shorter (show P.live μ x j from hu) hj)
  induction m,hm using Nat.le_induction with
  | base => rw [chosen,ite_eq_left (he le_rfl)]
  | succ m hm ih => rw [chosen,ite_eq_left (he (by omega)),ih]

/-- At any later depth the selected point belongs to
each earlier positive cell containing the prescribed future. -/
theorem retained (h : P.live μ x n) (hm : n ≤ m)
    (ha : ∀ n k, μ {u | P.key n u = k} ≠ 0 → P.key n (a n k) = k) (x₀ : X) :
    P.key n (P.chosen μ a x₀ x (m+1)) = P.key n x := by
  induction m,hm using Nat.le_induction with
  | base => rw [chosen,ite_eq_right h,ha _ _ h]
  | succ m hm ih =>
    rw [chosen]
    split
    · exact ih
    · next ht => exact P.shorter (by omega : n ≤ m+1) (ha _ _ ht)

end Flows.Billiards3D.Section.Density.Prefix
