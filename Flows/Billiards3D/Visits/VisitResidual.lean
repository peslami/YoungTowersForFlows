import Flows.Billiards3D.Visits.VisitMatched

/-! # VisitResidual -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.PairRates
variable {T : Table} {w u : Orbit T} {i : ℕ} {C lam : ℝ}

/-- The geometric series bound for the alignment
remaining at any collision. -/
def tailConstant (C lam : ℝ) := 2*C*(1-exp (-lam))⁻¹

/-- Tail positive. -/
theorem tail_positive (h : PairRates T C lam) : 0 < tailConstant C lam := by
  have hp := zero_lt_one.trans_le h.one
  have hl := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos h.positive))
  unfold tailConstant
  positivity

/-- Absolute value of the remaining alignment. -/
theorem tail_bound (h : PairRates T C lam) (ha : Agree w u (Ici 0)) (i : ℕ) :
    |forward w u i| ≤ tailConstant C lam * exp (-lam*i) := by
  have hs := hasSum_geometric_of_lt_one (exp_pos (-lam)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos h.positive))
  rw [forward,← norm_eq_abs]
  refine (tsum_of_norm_bounded (hs.mul_left (2*C*exp (-lam*i))) ?_).trans_eq
    (by unfold tailConstant; ring)
  intro j
  rw [norm_eq_abs,← Nat.cast_add]
  refine (h.later_time ha _).trans_eq ?_
  rw [Nat.cast_add,mul_add,exp_add,← exp_nat_mul,mul_comm (j:ℝ)]
  ring

/-- At an aligned pair of times within the same flight,
the distance on the quotient decays with the collision index. -/
theorem travel_bound (h : PairRates T C lam) (ha : Agree w u (Ici 0))
    (hT : T.FiniteHorizon) {M : Type} [MetricSpace M] [MeasurableSpace M]
    (S : Projection T M) (d : Control T) {t : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ t-forward w u 0)
    (hu : offset T+t ∈ Ico (u.elapsed i) (u.elapsed (i+1)))
    (hw : offset T+(t-forward w u 0) ∈ Ico (w.elapsed i) (w.elapsed (i+1))) :
    dist (S.project (T.flow t (u.atSection 0)))
      (S.project (T.flow (t-forward w u 0) (w.atSection 0))) ≤
      ((1+d.L)*C+tailConstant C lam)*exp (-lam*i) := by
  have he := Orbit.compare_travel hT S d ha ht hr hu hw
  rw [sub_sub_cancel,show forward w u 0-(u.elapsed i-w.elapsed i) = forward w u i by
    rw [Orbit.residual h ha i,add_sub_cancel_left]] at he
  have hf := h.future _ _ 0 i (by simp) ha
  rw [Int.cast_natCast,Int.cast_zero,sub_zero] at hf
  refine he.trans ?_
  rw [add_mul ((1+d.L)*C) (tailConstant C lam),mul_assoc (1+d.L)]
  exact add_le_add ((add_le_add (le_mul_of_one_le_left (norm_nonneg (dq w u i))
    (le_add_of_nonneg_right d.upper_pos.le)) le_rfl).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hf (by have := d.upper_pos; positivity)))
    (h.tail_bound ha i)

end Flows.Billiards3D.Section.PairRates
