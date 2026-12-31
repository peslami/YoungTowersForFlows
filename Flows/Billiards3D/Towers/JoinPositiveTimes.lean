import Flows.Billiards3D.Towers.JoinMeasTimes

/-! # A lower bound for both return times -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {K L b B : ℝ} {k : ℕ} (R : Steps S)

/-- Every positive return contains at least the prescribed number of flights. -/
theorem spacing_next (h₃ : A.Spaced k) (p : A.I × A.J) (hp : 1 ≤ A.hit R.next p) :
    k ≤ A.hit R.next p := by
  apply h₃.2 p _ hp
  rw [← A.next_return R p]
  exact (A.chart _).property

/-- Spacing prev. -/
theorem spacing_prev (h₃ : A.Spaced k) (p : A.I × A.J) (hp : 1 ≤ A.hit R.prev p) :
    k ≤ A.hit R.prev p := by
  apply h₃.2 (A.revisit R.prev p) _ hp
  rw [← A.return_forward R hp]
  exact (A.chart p).property

/-- Uniform positive lower bound for both roofs.
Only the difference of unstable shifts occurs in the second gap. -/
theorem times_lower_of_bounds (D : Control T) (v : A.J) (u : A.I) (U : ℝ)
    (h₃ : A.Spaced k) (ha : ∀ x y, |A.a x v y| ≤ B) (hb : ∀ y x, |A.b y u x| ≤ K)
    (hk : 1 + 2*B ≤ k*D.δ) (hk' : 1 + 2*K ≤ k*D.δ) :
    (∀ x, 1 ≤ A.futureTime R v x) ∧ (∀ y, 1 ≤ A.pastTime R u U y) := by
  constructor
  · intro x
    unfold futureTime
    split
    · rename_i hp
      let q := A.revisit R.next (x,v)
      have ht := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (A.spacing_next R h₃ _ hp)) D.gap.1.le).trans
        ((A.orbitAt (x,v)).elapsed_bounds D _).1
      unfold stableGap
      linarith only [hk,ht,(abs_le.mp (ha q.1 q.2)).1,(abs_le.mp (ha x v)).2]
    exact le_rfl
  intro y
  unfold pastTime
  split
  · rename_i hp
    let q := A.revisit R.prev (u,y)
    have ht := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (A.spacing_prev R h₃ _ hp)) D.gap.1.le).trans
      ((A.orbitAt q).elapsed_bounds D _).1
    unfold unstableGap
    linarith only [hk',ht,(abs_le.mp (hb y u)).1,(abs_le.mp (hb q.2 q.1)).2]
  exact le_rfl

end Flows.Billiards3D.Section.Block
