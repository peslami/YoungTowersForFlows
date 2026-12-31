module

public import Flows.Anosov.Passages.PassageDerivative
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Distortion from the two width estimates -/

@[expose] public section
open Set Real Finset
noncomputable section
namespace Flows.Anosov.Passage
variable {f g : ℕ → ℝ → ℝ} {I J : Set ℝ} {n i : ℕ} {m H η ν R x y : ℝ}

/-- Two geometric sums.
Bound the partial sum in either time direction by the full series. -/
theorem both_sums {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hi : i ≤ n)
    {k : ℕ → ℕ} (hk : k = id ∨ k = fun j => n-j) :
    ∑ j ∈ range i, q ^ k j ≤ (1-q)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hq hq'
  have hh := (h.summable.sum_le_tsum (range (n+1)) (fun j _ => pow_nonneg hq j)).trans_eq h.tsum_eq
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ_of_le hi))
    (fun j _ _ => pow_nonneg hq (k j))).trans ?_
  rcases hk with rfl | rfl
  · exact hh
  rw [← Finset.sum_range_reflect] at hh
  simpa only [Nat.add_sub_cancel] using hh

/-- Distortion constant.
Combine the derivative bounds with the geometric sum. -/
def distortionBound (m H η ν R : ℝ) := m⁻¹ * H * R ^ η * (1-exp (-ν*η))⁻¹

/-- Logarithmic oscillation for one axis.
Accumulate the Hölder differences of the logarithms over the itinerary. -/
theorem Regular.oscillation (h : Regular f I n m H η) (hν : 0 < ν) (hR : 0 ≤ R)
    (hi : i ≤ n) (hx : x ∈ I) (hy : y ∈ I)
    {k : ℕ → ℕ} (hk : k = id ∨ k = fun j => n-j)
    (hlen : ∀ j < n, dist (coord f j x) (coord f j y) ≤ R * exp (-ν*k j)) :
    |log |deriv (coord f i) x| - log (|deriv (coord f i) y|)| ≤ distortionBound m H η ν R := by
  have hm := h.positive
  have he := h.exponent
  have hH := h.bound
  have ht : exp (-ν*η) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hν) he)
  rw [(h.derivative hi hx).2.2,(h.derivative hi hy).2.2,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold distortionBound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (both_sums (exp_pos _).le ht hi hk)
    (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_range.mp hj).trans_le hi
  refine (log_bound hm (h.lower j hj' x hx) (h.lower j hj' y hy)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ((h.variation j hj' x hx y hy).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg (hlen j hj') he.le) hH))
    (inv_pos.mpr hm).le) ?_
  rw [mul_rpow hR (exp_pos _).le,← exp_mul,show -ν * (k j:ℝ) * η = (k j:ℝ) * (-ν*η)
    by ring,exp_nat_mul]
  exact le_of_eq (by ring)

/-- Distortion for both axes.
Use decay from opposite ends of the interval. -/
theorem distortion (hf : Regular f I n m H η) (hg : Regular g J n m H η)
    (hν : 0 < ν) (hR : 0 ≤ R)
    (hu : ∀ j < n, ∀ x ∈ I, ∀ y ∈ I,
      dist (coord f j x) (coord f j y) ≤ R * exp (-ν*((n-j:ℕ):ℝ)))
    (hs : ∀ j < n, ∀ x ∈ J, ∀ y ∈ J,
      dist (coord g j x) (coord g j y) ≤ R * exp (-ν*(j:ℝ))) (hi : i ≤ n) :
    (∀ x ∈ I, ∀ y ∈ I,
      |log |deriv (coord f i) x| - log (|deriv (coord f i) y|)| ≤ distortionBound m H η ν R) ∧
    (∀ x ∈ J, ∀ y ∈ J,
      |log |deriv (coord g i) x| - log (|deriv (coord g i) y|)| ≤ distortionBound m H η ν R) :=
  ⟨fun x hx y hy => hf.oscillation hν hR hi hx hy (Or.inr rfl)
    (fun j hj => hu j hj x hx y hy),
    fun x hx y hy => hg.oscillation hν hR hi hx hy (Or.inl rfl)
    (fun j hj => hs j hj x hx y hy)⟩

end Flows.Anosov.Passage
