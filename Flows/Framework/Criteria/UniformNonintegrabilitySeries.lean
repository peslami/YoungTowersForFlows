module

public import Flows.Framework.Criteria.UniformNonintegrability

/-! # Uniform convergence and differentiation of the centered sum -/

@[expose] public section
open Set Filter Topology
namespace Flows.Framework.IntervalBranches
noncomputable section
variable {ι : Type*} (D : IntervalBranches ι) (a : ℕ → ι) {z x y : ℝ}

/-- Centered series. The fixed point z is
subtracted term by term before summing. -/
def potential (z x : ℝ) := ∑' n, D.term a z n x

/-- Series of derivatives. The result does
not depend on the chosen center. -/
def gradient (x : ℝ) := ∑' n, D.slope a n x

/-- Common summable majorant. -/
theorem majorant : Summable fun n : ℕ => D.K * D.lam^n :=
  (summable_geometric_of_lt_one D.positive.le D.strict).mul_left _

/-- Majorant for the centered increment. -/
theorem increment_bound (hz : z ∈ D.I) (n : ℕ) (x : ℝ) (hx : x ∈ D.I) :
    ‖D.term a z n x‖ ≤ D.K * D.lam^n :=
  (D.term_bound a hz n x hx).trans (mul_le_of_le_one_right
    (mul_nonneg D.bound (pow_nonneg D.positive.le _)) (D.unit _ hx _ hz))

/-- Uniform convergence on the whole interval.
Both estimates are independent of the sequence a. -/
theorem uniform (hz : z ∈ D.I) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, D.term a z n x)
      (D.potential a z) atTop D.I ∧
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, D.slope a n x)
      (D.gradient a) atTop D.I :=
  ⟨tendstoUniformlyOn_tsum_nat D.majorant (D.increment_bound a hz),
    tendstoUniformlyOn_tsum_nat D.majorant (D.slope_bound a)⟩

/-- Continuity on the interval. -/
theorem continuous_series (hz : z ∈ D.I) :
    ContinuousOn (D.potential a z) D.I ∧ ContinuousOn (D.gradient a) D.I := by
  refine ⟨continuousOn_tsum (fun n x hx => (D.term_deriv a z n x hx).continuousWithinAt)
    D.majorant (D.increment_bound a hz),continuousOn_tsum ?_ D.majorant (D.slope_bound a)⟩
  intro n
  exact ((D.roof_cont _).comp (fun x hx => (D.point_deriv a n x hx).continuousWithinAt)
    (D.point_maps a n)).mul (D.speed_cont a n)

/-- Differentiation between two points.
The open interval avoids endpoint derivatives. -/
theorem derivative (hz : z ∈ D.I) (hx : x ∈ D.I) (hy : y ∈ D.I)
    (s : ℝ) (hs : s ∈ Ioo x y) : HasDerivAt (D.potential a z) (D.gradient a s) s := by
  have hsub : Ioo x y ⊆ D.I := Ioo_subset_Icc_self.trans (D.convex.ordConnected.out hx hy)
  exact hasDerivAt_tsum_of_isPreconnected (g := D.term a z) (g' := D.slope a)
    D.majorant isOpen_Ioo isPreconnected_Ioo (fun n t ht =>
      (D.term_deriv a z n t (hsub ht)).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds ht) hsub))
    (fun n t ht => D.slope_bound a n t (hsub ht)) hs
    (Summable.of_norm_bounded D.majorant fun n => D.increment_bound a hz n s (hsub hs)) hs

/-- Fundamental theorem for the centered series.
The integral is oriented from x to y. -/
theorem integral (hz : z ∈ D.I) (hx : x ∈ D.I) (hy : y ∈ D.I) :
    (∫ t in x..y, D.gradient a t) = D.potential a z y - D.potential a z x := by
  have aux (u v : ℝ) (hu : u ∈ D.I) (hv : v ∈ D.I) (he : u ≤ v) :
      (∫ t in u..v, D.gradient a t) = D.potential a z v - D.potential a z u := by
    have h := D.convex.ordConnected.out hu hv
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he
      ((D.continuous_series a hz).1.mono h) (D.derivative a hz hu hv)
      (((D.continuous_series a hz).2.mono h).intervalIntegrable_of_Icc he)
  rcases le_total x y with h | h
  · exact aux _ _ hx hy h
  rw [intervalIntegral.integral_symm,aux _ _ hy hx h,neg_sub]

/-- Uniform Lipschitz estimate.
The total cost of the increments is the geometric sum. -/
theorem potential_bound (hz : z ∈ D.I) (hx : x ∈ D.I) :
    |D.potential a z x| ≤ D.K * (1-D.lam)⁻¹ * |x-z| := by
  have h := D.majorant.mul_right |x-z|
  have hi : Summable (fun n => ‖D.term a z n x‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => D.term_bound a hz n x hx) h
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum
    (fun n => D.term_bound a hz n x hx) h).trans_eq ?_)
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one D.positive.le D.strict]

end
end Flows.Framework.IntervalBranches
