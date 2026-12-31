module

public import Flows.Anosov.RelativeMotion.RelativeProduct

/-! # Projected error at one step -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {I J : Set ℝ}
    {n i : ℕ} {S : Itinerary A n} {r : ℝ} {R : Slice U n r}
    {D B q y x z H C ν η θ L j a : ℝ} {l : ℝ → ℝ → ℝ}

/-- Oscillation of the mixed derivative.
Use the contraction of the stable label to obtain geometric decay. -/
theorem mixed_difference (hS : R.Tracks s S) (hi : i < n)
    (hx : x ∈ R.I) (hy : y ∈ R.J) (hz : z ∈ R.J)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (he : 0 < η) (hq : exp (-ν*η) ≤ q)
    (ht : TimeEstimate η H (S.a i) (S.realized i))
    (hw : dist (coord S.g i z) (coord S.g i y) ≤ C*exp (-ν*i)) :
    |mixed S i x z| ≤ H ∧ |mixed S i x y| ≤ H ∧
      |mixed S i x z - mixed S i x y| ≤ H*C^η*q^i := by
  obtain ⟨_,hu,h⟩ := ht _ (hS.realized hi.le hx hz)
  refine ⟨hu,(ht _ (hS.realized hi.le hx hy)).2.1,?_⟩
  have hh := h _ (hS.realized hi.le hx hy)
  rw [← dist_eq_norm,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hh
  have hd := hh.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hw he.le) hH)
  rw [Real.mul_rpow hC (exp_pos _).le,← Real.exp_mul,show -ν*(i:ℝ)*η = i*(-ν*η)
    by ring,exp_nat_mul,← mul_assoc] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hq _) (by positivity))

/-- One-step subtraction.
Replace the ratio by a prescribed approximation to its limit. -/
theorem Limit.step (h : Limit s U I J y r D B θ l)
    (hS : R.Tracks s S) (hi : i < n) (hx : x ∈ I) (hx' : x ∈ R.I) (hJ : J ⊆ R.J)
    (hy : y ∈ J) (hz : z ∈ J)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (he : 0 < η) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hj : 0 ≤ j) (hθ : 0 < θ) (hθ' : θ ≤ q) (hq : exp (-ν*η) ≤ q)
    (ht : TimeEstimate η H (S.a i) (S.realized i))
    (hw : dist (coord S.g i z) (coord S.g i y) ≤ C*exp (-ν*i))
    (hd : |deriv (coord S.f i) x * deriv (coord S.g i) y| ≤ L*j)
    (ha : dist a (l x z) ≤ B*q^i) :
    let K := productBound D H B L (H*C^η)
    |term S i x z| ≤ K * j ∧ |term S i x z - a*term S i x y| ≤ K*q^i*j := by
  obtain ⟨hr,hr'⟩ := h.finite x hx n R S hS hx' hJ i hi.le z hz
  have hp := (exp_pos _).trans_le hr.1
  have hn : deriv (coord S.g i) y ≠ 0 := by
    intro hn
    simp [rho,hn] at hp
  obtain ⟨hu,hv,hk⟩ := mixed_difference hS hi hx' (hJ hy) (hJ hz) hH hC he hq ht hw
  have hb : |rho S.g i y z - a| ≤ 2*B*q^i := by
    rw [← Real.dist_eq,two_mul,add_mul]
    exact (dist_triangle _ (l x z) _).trans (add_le_add
      (hr'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le hθ' i) hB))
      ((dist_comm _ _).trans_le ha))
  rw [term_eq hn x z]
  exact product_bound hB hL hj (pow_nonneg (hθ.le.trans hθ') _) hd
    ((abs_of_pos hp).trans_le hr.2) hb hu hv hk

end Flows.Anosov.Relative
