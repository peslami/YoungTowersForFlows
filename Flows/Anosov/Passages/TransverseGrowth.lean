module

public import Flows.Anosov.Geometry.HeightsIterate
public import Mathlib.Topology.Baire.Lemmas

/-! # Uniform growth for arbitrary elapsed time -/

@[expose] public section
open Set MeasureTheory Real Metric
noncomputable section
namespace Flows.Anosov.Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Lipschitz control near zero.
Use the Baire theorem for the closed sets of times with a prescribed integer Lipschitz bound. -/
theorem near_zero :
    ∃ a K : ℝ, 0 < a ∧ 1 ≤ K ∧ ∀ t : ℝ, |t| ≤ a →
      ∀ x y, dist (A.act t x) (A.act t y) ≤ K * dist x y := by
  let S := fun n : ℕ => {t : ℝ | ∀ x y, dist (A.act t x) (A.act t y) ≤ n * dist x y}
  have hh (x : M) : Continuous (fun t => A.act t x) :=
    A.joint.comp (continuous_id.prodMk continuous_const)
  have hc (n) : IsClosed (S n) := by
    unfold S
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((hh x).dist (hh y)) continuous_const
  have he : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨L,_,h⟩ := Flow.Heights.fixed_time A t
    obtain ⟨n,hn⟩ := exists_nat_gt L
    exact mem_iUnion.mpr ⟨n,fun x y => (h x y).trans
      (mul_le_mul_of_nonneg_right hn.le dist_nonneg)⟩
  obtain ⟨n,t,ht⟩ := nonempty_interior_of_iUnion_of_closed hc he
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨L,_,h⟩ := Flow.Heights.fixed_time A (-t)
  refine ⟨a/2,max 1 (n*L),half_pos ha,le_max_left _ _,?_⟩
  intro u hu x y
  have hp : u+t ∈ S n := hs (mem_ball.mpr (by
    rw [Real.dist_eq,add_sub_cancel_right]
    exact hu.trans_lt (half_lt_self ha)))
  have hx := hp (A.act (-t) x) (A.act (-t) y)
  rw [A.add,A.add,add_neg_cancel_right] at hx
  refine hx.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (h x y) (Nat.cast_nonneg n)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Exponential growth in either direction.
Divide time into uniformly controlled pieces and multiply the Lipschitz bounds. -/
theorem growth :
    ∃ K L : ℝ, 1 ≤ K ∧ 0 < L ∧ ∀ s : ℝ, |s| = 1 →
      ∀ t : ℝ, 0 ≤ t → ∀ x y,
        dist (A.act (s*t) x) (A.act (s*t) y) ≤ K * exp (L*t) * dist x y := by
  obtain ⟨a,K,ha,hK,h⟩ := near_zero A
  have hk := zero_lt_one.trans_le hK
  refine ⟨K,K/a,hK,by positivity,?_⟩
  intro s hs t ht x y
  let n := ⌊t/a⌋₊
  have hn : (n:ℝ)*a ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
  have hn' : t < ((n:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hr : |s*(t-n*a)| ≤ a := by
    rw [abs_mul,hs,one_mul,abs_of_nonneg (sub_nonneg.mpr hn)]
    linarith
  have hu : ∀ x y, dist (A.act (s*a) x) (A.act (s*a) y) ≤ exp K * dist x y := by
    intro x y
    exact (h _ (by rw [abs_mul,hs,one_mul,abs_of_pos ha]) x y).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K]) dist_nonneg)
  have hv := Flow.Heights.iterate_bound A hu n x y
  have hz : K*n ≤ K/a*t := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hk.le)
  have he := h _ hr (A.act (n*(s*a)) x) (A.act (n*(s*a)) y)
  rw [A.add,A.add,show s*(t-n*a)+n*(s*a) = s*t by ring] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hz) dist_nonneg)) hk.le)

end Flows.Anosov.Transverse
