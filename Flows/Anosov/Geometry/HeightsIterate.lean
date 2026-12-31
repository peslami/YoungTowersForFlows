module

public import Flows.Anosov.Geometry.HeightsUnitTime

/-! # Growth of orbit separation -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Bound under iteration.
Iterate the time map and multiply its Lipschitz bounds. -/
theorem iterate_bound {t L : ℝ}
    (h : ∀ x y, dist (A.act t x) (A.act t y) ≤ exp L * dist x y) (n : ℕ) (x y : M) :
    dist (A.act (n*t) x) (A.act (n*t) y) ≤ exp (L*n) * dist x y := by
  induction n with
  | zero => simp [A.zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,← A.add,← A.add,
      mul_add,mul_one,exp_add,mul_comm (exp _),mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

/-- Common growth exponent.
Combine the constants for the two unit times. -/
theorem growth :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, |t| = 1 → ∀ n : ℕ, ∀ x y : M,
      dist (A.act (n*t) x) (A.act (n*t) y) ≤ exp (L*n) * dist x y := by
  obtain ⟨K,hK,h⟩ := fixed_time A 1
  obtain ⟨D,hD,d⟩ := fixed_time A (-1)
  refine ⟨log (K+D),log_pos (by linarith),fun t ht =>
    iterate_bound A (t := t) ?_⟩
  intro x y
  rw [exp_log (by linarith : 0 < K+D)]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht with rfl|rfl
  · exact (h _ _).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  exact (d _ _).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end Flows.Anosov.Flow.Heights
