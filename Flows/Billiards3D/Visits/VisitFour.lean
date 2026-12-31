import Flows.Billiards3D.Visits.VisitOscillation

/-! # VisitFour -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.PairRates
variable {T : Table} {w u y v : Orbit T} {n : ℕ} {C lam : ℝ}

/-- The alignment series converges absolutely on every
pair sharing the future. -/
theorem future_sum (h : PairRates T C lam) (hw : Agree w u (Ici 0)) :
    Summable (fun i : ℕ => diff w u i) := by
  have hs := hasSum_geometric_of_lt_one (exp_pos (-lam)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos h.positive))
  apply Summable.of_norm_bounded (hs.summable.mul_left (2*C))
  intro i
  rw [norm_eq_abs,← exp_nat_mul,mul_comm (i:ℝ)]
  exact h.later_time hw i

/-- Summing the four-flight estimate gives the
exponential modulus for the forward alignment. -/
theorem four_sum (h : PairRates T C lam) (hw : Agree w u (Ici 0))
    (hy : Agree y v (Ici 0)) (hx : Agree w y (Iic n)) (hu : Agree u v (Iic n)) :
    |forward w u 0 - forward y v 0| ≤
      (4*C*exp lam*(1-exp (-(lam/3)))⁻¹)*exp (-(lam/3)*n) := by
  have hs := hasSum_geometric_of_lt_one (exp_pos (-(lam/3))).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (by have := h.positive; positivity)))
  simp only [forward,Nat.cast_zero,zero_add]
  rw [← (h.future_sum hw).tsum_sub (h.future_sum hy),← norm_eq_abs]
  refine (tsum_of_norm_bounded (hs.mul_left (4*C*exp lam*exp (-(lam/3)*n))) ?_).trans_eq
    (by ring)
  intro i
  rw [norm_eq_abs]
  exact h.four_time hw hy hx hu i

end Flows.Billiards3D.Section.PairRates
