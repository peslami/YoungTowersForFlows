module

public import Flows.Anosov.RelativeMotion.RelativeAtReference

/-! # The mixed derivative with a fixed reference Jacobian -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n i : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y u z a G : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Mixed term bound.
Combine the direct and subtracted estimates. -/
def Parameters.termBound (P : Parameters A) (G : ℝ) :=
  max (productBound P.D P.H P.B (exp P.osc * G) (P.H*P.L^P.η)) 1

/-- Comparison with a reference ratio.
Keep the normalization fixed while varying the unstable variable. -/
theorem AtReference.compare (h : AtReference P R S x y J w j G) (hi : i < n)
    (hu : u ∈ R.I) (hz : z ∈ J) (ha : dist a (w z) ≤ P.B*P.q^i) :
    |term S i u z| ≤ P.termBound G * j i ∧
    |term S i u z - a*term S i u y| ≤ P.termBound G * P.q^i * j i := by
  obtain ⟨hr,hr'⟩ := h.ratios i hi.le z hz
  have hp := (exp_pos _).trans_le hr.1
  have hn := ((P.regular h.tracked).2.derivative hi.le (h.inside h.stable)).2.1
  have ht := P.times n S h.tracked.2.1 i hi
  have hw := (P.widths U n R S h.tracked i hi.le).2 z (h.inside hz) y (h.inside h.stable)
  obtain ⟨hu',hv,hk⟩ := mixed_difference h.tracked hi hu (h.inside h.stable) (h.inside hz)
    P.mixed P.length P.exponent P.first ht hw
  have hb : |rho S.g i y z - a| ≤ 2*P.B*P.q^i := by
    rw [← Real.dist_eq,two_mul,add_mul]
    exact (dist_triangle _ (w z) _).trans (add_le_add hr' ((dist_comm _ _).trans_le ha))
  have hj := (h.positive i).le
  have hq := pow_nonneg P.positive.le i
  obtain ⟨h₁,h₂⟩ := product_bound P.error (mul_nonneg (exp_pos _).le h.bound.le) hj hq
    (h.product_at hi.le hu) ((abs_of_pos hp).trans_le hr.2) hb hu' hv hk
  rw [term_eq hn u z]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj),
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hq) hj)⟩

/-- For Lemma 13.2. One-flight estimate with a fixed Jacobian.
Apply the same estimate to both possible subtractions. -/
theorem AtReference.one_flight (h : AtReference P R S x y J w j G) (hi : i < n)
    (hu : u ∈ R.I) (hz : z ∈ J) :
    OneFlight S i u y z (w z) (P.termBound G) P.q (j i) := by
  have ht := (h.ratios n le_rfl z hz).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one P.positive.le P.decay.le hi.le) P.error)
  have hl : dist (w z) (w z) ≤ P.B*P.q^i := by
    rw [dist_self]
    exact mul_nonneg P.error (pow_nonneg P.positive.le _)
  exact ⟨(h.compare hi hu hz ht).1,(h.compare hi hu hz ht).2,(h.compare hi hu hz hl).2⟩

end Flows.Anosov.Relative
