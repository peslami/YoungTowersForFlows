module

public import Flows.Framework.Criteria.UniformNonintegrabilityClock

/-! # From a uniform derivative gap to two cylinders of pasts -/

@[expose] public section
open Set Filter Topology
namespace Flows.Framework.IntervalBranches
noncomputable section
variable {ι : Type*} (D : IntervalBranches ι) {a b : ℕ → ι} {n : ℕ} {x : ℝ}

/-- Agreement on a finite word. The first n branch
symbols determine the first n terms of the derivative series. -/
theorem slope_eq (h : b ∈ PiNat.cylinder a n) {j : ℕ} (hj : j < n) (x : ℝ) :
    D.slope b j x = D.slope a j x := by
  have he (k : ℕ) (hk : k ≤ n) :
      D.point b k x = D.point a k x ∧ D.speed b k x = D.speed a k x := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨hp,hs⟩ := ih (by omega)
      simp only [point,speed,Function.comp_apply,h k hk,hp,hs,and_self]
  obtain ⟨hp,hs⟩ := he j hj.le
  rw [slope,slope,hp,hs,h j hj]

/-- Derivative remainder. The bound is uniform
in the entire past and the interval point. -/
theorem remainder (a : ℕ → ι) (n : ℕ) (hx : x ∈ D.I) :
    |D.gradient a x - ∑ j ∈ Finset.range n, D.slope a j x| ≤
      D.K * D.lam^n * (1-D.lam)⁻¹ := by
  have hs := Summable.of_norm_bounded D.majorant fun j => D.slope_bound a j x hx
  rw [gradient,← hs.sum_add_tsum_nat_add n,add_sub_cancel_left,← Real.norm_eq_abs]
  have hb (j : ℕ) : ‖D.slope a (j+n) x‖ ≤ D.K * D.lam^n * D.lam^j :=
    (D.slope_bound a (j+n) x hx).trans_eq (by rw [add_comm,pow_add,mul_assoc])
  have hu := (summable_geometric_of_lt_one D.positive.le D.strict).mul_left (D.K * D.lam^n)
  have hi := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hu
  refine (norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum hb hu).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one D.positive.le D.strict]

/-- Change after a common prefix. -/
theorem gradient_change (h : b ∈ PiNat.cylinder a n) (hx : x ∈ D.I) :
    |D.gradient b x - D.gradient a x| ≤ 2 * (D.K * D.lam^n * (1-D.lam)⁻¹) := by
  have hb := D.remainder b n hx
  rw [Finset.sum_congr rfl (fun i hi => D.slope_eq h (Finset.mem_range.mp hi) x)] at hb
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hb
    ((abs_sub_comm _ _).le.trans (D.remainder a n hx)))

/-- Persistence on two cylinders. A lower bound
for one pair, uniform over the interval, survives arbitrary changes
of both pasts after one sufficiently long prefix. -/
theorem cylinders {δ : ℝ} (hd : 0 < δ)
    (h : ∀ x ∈ D.I, δ ≤ |D.gradient b x - D.gradient a x|) :
    ∃ n : ℕ, ∀ a' ∈ PiNat.cylinder a n, ∀ b' ∈ PiNat.cylinder b n,
      ∀ x ∈ D.I, δ/2 ≤ |D.gradient b' x - D.gradient a' x| := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one D.positive.le D.strict).const_mul
    D.K).mul_const (1-D.lam)⁻¹
  simp only [mul_zero,zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < δ/8 by positivity))).exists
  refine ⟨n,fun a' ha b' hb x hx => ?_⟩
  have hh := abs_sub_le (D.gradient b x) (D.gradient b' x) (D.gradient a x)
  rw [abs_sub_comm (D.gradient b x) (D.gradient b' x)] at hh
  linarith only [hn,h x hx,D.gradient_change ha hx,D.gradient_change hb hx,hh,
    abs_sub_le (D.gradient b' x) (D.gradient a' x) (D.gradient a x)]

/-- Difference across the interval.
Apply the mean value theorem to the difference of the two
centered series, so no sign choice is needed for the derivative. -/
theorem gap {δ : ℝ} (h : ∀ t ∈ D.I, δ ≤ |D.gradient b t - D.gradient a t|)
    {z y : ℝ} (hz : z ∈ D.I) (hx : x ∈ D.I) (hy : y ∈ D.I) :
    δ*|x-y| ≤ |(D.potential b z y - D.potential a z y) -
      (D.potential b z x - D.potential a z x)| := by
  let F := fun s => D.potential b z s - D.potential a z s
  have aux (s t : ℝ) (hs : s ∈ D.I) (ht : t ∈ D.I) (hlt : s < t) :
      δ*|t-s| ≤ |F t - F s| := by
    obtain ⟨p,hp,he⟩ := exists_hasDerivAt_eq_slope F
      (fun p => D.gradient b p - D.gradient a p) hlt
      (((D.continuous_series b hz).1.sub (D.continuous_series a hz).1).mono
        (D.convex.ordConnected.out hs ht))
      (fun p hp => (D.derivative b hz hs ht p hp).sub (D.derivative a hz hs ht p hp))
    have hh := h p (D.convex.ordConnected.out hs ht (Ioo_subset_Icc_self hp))
    rw [he,abs_div] at hh
    exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hlt.ne'))).mp hh
  rcases lt_trichotomy x y with ht | ht | ht
  · rw [abs_sub_comm x y]
    exact aux x y hx hy ht
  · simp [ht]
  rw [abs_sub_comm (D.potential b z y - _)]
  exact aux y x hy hx ht

end
end Flows.Framework.IntervalBranches
