import Flows.Billiards3D.Towers.JoinPositiveTimes
import Flows.Billiards3D.Exchange.Metric

/-! # The shift bound is chosen before the return spacing -/

open Set Billiard3D MeasureTheory Filter Real
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {C lam γ L W : ℝ}

/-- Both absolute shifts from the central collision.
The bound involves the pair rates, the section offset and the Q2 constant only. -/
theorem shifts_uniform (hT : T.FiniteHorizon) (hp : PairRates T C lam)
    (A : Block S) {H : A.I × A.J → ℝ} (h₁ : A.Q1 H W)
    (h₂ : A.Q2 γ L) (hL : 1 ≤ L) :
    let B := L*((1+offset T)*(2*C))
    (∀ x y v, |A.a x y v| ≤ B) ∧ (∀ y x u, |A.b y x u| ≤ B) := by
  have bound (p q : A.I × A.J) (ha : Agree (A.orbitAt p) (A.orbitAt q) (Icc 0 0)) :
      dist (A.point p) (A.point q) ≤ (1+offset T)*(2*C) := by
    have hh := hp.diameter hT S 0
      ⟨A.point p,A.inside (A.chart p).property⟩ ⟨A.point q,A.inside (A.chart q).property⟩
    simp only [Nat.cast_zero,neg_zero,mul_zero,exp_zero,mul_one] at hh
    exact hh ha
  have hl := zero_le_one.trans hL
  constructor
  · intro x y v
    have hh := (h₂.1 x y v).2 0
    simp only [Nat.cast_zero,mul_zero,exp_zero,mul_one] at hh
    exact (le_add_of_nonneg_left dist_nonneg).trans (hh.trans (mul_le_mul_of_nonneg_left
      (bound _ _ ((h₁.1 x y v).mono Icc_subset_Ici_self)) hl))
  intro y x u
  exact (b_bound h₂ y x u).trans (mul_le_mul_of_nonneg_left
    (bound _ _ ((h₁.2.1 y x u).mono Icc_subset_Iic_self)) hl)

/-- Uniform choice of the spacing.
Choose the shift bound and the spacing threshold before the block. -/
theorem eventual_times (hT : T.FiniteHorizon) (hp : PairRates T C lam)
    (D : Control T) (S : Projection T M) (R : Steps S) (hL : 1 ≤ L) :
    ∀ᶠ k : ℕ in atTop, ∀ (A : Block S) (H : A.I × A.J → ℝ) W γ,
      A.Q1 H W → A.Q2 γ L → A.Spaced k → ∀ v u U,
        (∀ x, 1 ≤ A.futureTime R v x) ∧ (∀ y, 1 ≤ A.pastTime R u U y) := by
  let B := L*((1+offset T)*(2*C))
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+2*B)/D.δ)
  filter_upwards [eventually_ge_atTop m] with k hk A H W γ h₁ h₂ h₃ v u U
  have hb : 1+2*B ≤ k*D.δ :=
    (div_le_iff₀ D.gap.1).mp (hm.le.trans (Nat.cast_le.mpr hk))
  obtain ⟨ha,hb'⟩ := shifts_uniform hT hp A h₁ h₂ hL
  exact A.times_lower_of_bounds R D v u U h₃ (fun x y => ha x v y)
    (fun y x => hb' y u x) hb hb

end Flows.Billiards3D.Section.Block
