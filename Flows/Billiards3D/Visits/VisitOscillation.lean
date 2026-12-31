import Flows.Billiards3D.Geometry.Alignment

/-! # VisitOscillation -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.PairRates
variable {T : Table} {w u y v : Orbit T} {n : ℕ} {C lam : ℝ}

/-- Future agreement controls a flight difference
including the far endpoint of the flight. -/
theorem later_time (h : PairRates T C lam) (hw : Agree w u (Ici 0)) (i : ℕ) :
    |diff w u i| ≤ 2*C*exp (-lam*i) := by
  have he (j : ℤ) (hj : (i:ℤ) ≤ j) : ‖dq w u j‖ ≤ C*exp (-lam*i) := by
    have hp := h.future w u 0 j (by omega) hw
    rw [Int.cast_zero,sub_zero] at hp
    refine ((le_add_of_nonneg_right (norm_nonneg _)).trans hp).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hj) (neg_nonpos.mpr h.positive.le)))
      (zero_le_one.trans h.one)
  exact (hw.time (i := i) (by simp) (by simp; omega)).trans
    (by linarith only [he i le_rfl,he ((i:ℤ)+1) (by omega)])

/-- Past agreement through the terminal collision gives
the complementary estimate at earlier flights. -/
theorem earlier_time (h : PairRates T C lam) (hw : Agree w u (Iic n))
    (i : ℕ) (hi : i < n) :
    |diff w u i| ≤ 2*C*exp (-lam*((n:ℝ)-i-1)) := by
  have he (j : ℤ) (hj : j ≤ (i:ℤ)+1) :
      ‖dq w u j‖ ≤ C*exp (-lam*((n:ℝ)-i-1)) := by
    have hp := h.past w u j n (by omega) hw
    rw [Int.cast_natCast] at hp
    refine ((le_add_of_nonneg_right (norm_nonneg _)).trans hp).trans ?_
    have ht : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith only [ht]) (neg_nonpos.mpr h.positive.le)))
      (zero_le_one.trans h.one)
  exact (hw.time (i := i) (by simp; omega) (by simp; omega)).trans
    (by linarith only [he i (by omega),he ((i:ℤ)+1) le_rfl])

/-- A geometric bound on the four flight lengths
uses future agreement after the midpoint and past agreement before it. -/
theorem four_time (h : PairRates T C lam) (hw : Agree w u (Ici 0))
    (hy : Agree y v (Ici 0)) (hx : Agree w y (Iic n)) (hu : Agree u v (Iic n))
    (i : ℕ) :
    |diff w u i - diff y v i| ≤
      (4*C*exp lam*exp (-(lam/3)*n))*exp (-(lam/3))^i := by
  have hc := zero_le_one.trans h.one
  have hl := h.positive
  have hs (t : ℝ) (ht : ((n:ℝ)+i)/3-1 ≤ t) :
      4*C*exp (-lam*t) ≤ 4*C*exp lam*exp (-(lam/3)*n)*exp (-(lam/3))^i := by
    rw [← exp_nat_mul,mul_assoc (4*C),mul_assoc (4*C),← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht hl.le])
  by_cases hi : n ≤ 2*i
  · have ht : (n:ℝ) ≤ 2*(i:ℝ) := by exact_mod_cast hi
    refine (abs_sub _ _).trans (le_trans ?_ (hs i (by linarith only [ht])))
    linarith only [h.later_time hw i,h.later_time hy i]
  have ht : 2*(i:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*i ≤ n by omega)
  have hj : i < n := by omega
  rw [show diff w u i - diff y v i = diff w y i - diff u v i by unfold diff; ring]
  refine (abs_sub _ _).trans (le_trans ?_ (hs ((n:ℝ)-i-1) (by linarith only [ht])))
  linarith only [h.earlier_time hx i hj,h.earlier_time hu i hj]

end Flows.Billiards3D.Section.PairRates
