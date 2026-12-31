import Flows.Billiards3D.Visits.VisitBand

/-! # VisitSeries -/

open MeasureTheory Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Flight
variable {lam t l L K : ℝ}

/-- Convert the exponential bound in the flight
index to a rate per unit time. -/
def speed (lam L : ℝ) := lam / (2*L)
/-- Cost. -/
def cost (lam K : ℝ) := K*exp (lam/2)*(1-exp (-(lam/2)))⁻¹

/-- Every flight meeting the observation interval pays
the same exponential factor in time. The remaining geometric series
is summable over every finite selection of flight indices. -/
theorem series (hp : 0 < lam) (hl : 0 < L) (hk : 0 ≤ K)
    (F : Finset ℕ) (hF : ∀ i ∈ F, t-l ≤ ((i:ℝ)+1)*L) :
    (∑ i ∈ F, K*exp (-lam*i)) ≤ cost lam K * exp (-speed lam L * (t-l)) := by
  have hs := hasSum_geometric_of_lt_one (exp_pos (-(lam/2))).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hp)))
  let B := K*exp (lam/2)*exp (-speed lam L * (t-l))
  have hb : 0 ≤ B := by unfold B; positivity
  refine le_trans ?_ (((hs.mul_left B).summable.sum_le_tsum F
    (fun i _ => mul_nonneg hb (pow_nonneg (exp_pos _).le i))).trans_eq
    ((hs.mul_left B).tsum_eq.trans (by unfold B cost; ring)))
  refine Finset.sum_le_sum fun i hi => ?_
  unfold B
  rw [← exp_nat_mul,mul_assoc K,mul_assoc K,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hk
  apply exp_le_exp.mpr
  have he : speed lam L * L = lam/2 := by unfold speed; field_simp
  have h := mul_le_mul_of_nonneg_left (hF i hi)
    (show 0 ≤ speed lam L by unfold speed; positivity)
  rw [mul_left_comm,he] at h
  linarith only [h]

end Flows.Billiards3D.Section.Flight
