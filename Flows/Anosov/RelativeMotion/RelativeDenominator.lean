module

public import Flows.Anosov.RelativeMotion.RelativeLoss
public import Flows.Anosov.RelativeMotion.RelativeIntervalEstimates
public import Flows.Anosov.RelativeMotion.RelativeTestLimit

/-! # Replacing limiting relative lengths -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {v t z u p r B δ ε l : ℝ}

/-- One denominator.
Control the change after normalization by the unstable width. -/
theorem Parameters.denominator (P : Parameters A) (G : ℝ) (hl : 0 < l)
    (hδ : 0 ≤ δ) (he : P.q * exp (2*δ) < 1) (hB : 0 ≤ B)
    (hv : v < t) (hz : z ∈ Icc v t) (hu : u ∈ Icc v t) (hd : z < u)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Box A) (R : Slice U n P.r) (S : Itinerary A n)
      (a b x y : ℝ) (w : ℝ → ℝ) (j : ℕ → ℝ),
      AtReference P R S x y (Icc v t) w j G → Weight (Icc v t) P.D w →
      Reached (P := P) R S a b l → OrdConnected R.I →
      (∀ i ≤ n, j i ≤ B * exp (2*δ*i)) →
      let F := (A.coefficients U.b).time a b z u
      |F / ell (rho S.g n y) z u - F / ell w z u| ≤ ε * (b-a) := by
  let K := P.common G l * P.L^P.α * P.B * |u-z|^P.α * (exp P.D ^ 2 / (u-z))
  have hK : 0 ≤ K := by
    have := P.common_pos G hl
    have := P.length
    have := P.error
    have := sub_pos.mpr hd
    unfold K
    positivity
  filter_upwards [growing_sum P.positive.le hδ he hB hK hε] with n hn
  intro U R S a b x y w j h hw hR ho hj F
  have ha := hR.inside (left_mem_Icc.mpr hR.order.le)
  have hb := hR.inside (right_mem_Icc.mpr hR.order.le)
  have hf := h.weight ordConnected_Icc
  have ht := ell_difference ordConnected_Icc hz hu hf.continuous hw.continuous
    (fun z hz => (h.ratios n le_rfl z hz).2)
  have hh := (h.circuits hR ho ha hb hv hw).1 z hz u hu
  have hw' : dist (coord S.f n b) (coord S.f n a) ≤ P.L := by
    simpa using (P.widths U n R S h.tracked n le_rfl).1 _ hb _ ha
  have hp := sub_pos.mpr hR.order
  have hs : 0 ≤ 1 + ∑ i ∈ Finset.range (n+1), j i :=
    add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => (h.positive i).le))
  have hd' := sub_pos.mpr hd
  have h₁ := P.positive
  have h₂ := P.error
  have h₃ := P.common_pos G hl
  have h₄ := Real.rpow_le_rpow dist_nonneg hw' P.interval.le
  refine (hf.quotient (t := F) hw hz hu hd ht).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn j hj).le hp.le)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h₄ hp.le) h₃.le) hs) (by positivity))) (by positivity))
    (by positivity)).trans_eq ?_
  unfold K
  ring

/-- Two denominators.
Combine the errors in the test difference. -/
theorem Parameters.test_error (P : Parameters A) (G : ℝ) (hl : 0 < l)
    (hδ : 0 ≤ δ) (he : P.q * exp (2*δ) < 1) (hB : 0 ≤ B)
    (hv : v < t) (hz : z ∈ Icc v t) (hu : u ∈ Icc v t) (hd : z < u)
    (hp : p ∈ Icc v t) (hr : r ∈ Icc v t) (hd' : p < r) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Box A) (R : Slice U n P.r) (S : Itinerary A n)
      (a b x y : ℝ) (w : ℝ → ℝ) (j : ℕ → ℝ),
      AtReference P R S x y (Icc v t) w j G → Weight (Icc v t) P.D w →
      Reached (P := P) R S a b l → OrdConnected R.I →
      (∀ i ≤ n, j i ≤ B * exp (2*δ*i)) →
      let F := (A.coefficients U.b).time a b
      |test (rho S.g n y) F z u p r - test w F z u p r| ≤ ε * (b-a) := by
  filter_upwards [P.denominator G hl hδ he hB hv hz hu hd (half_pos hε),
    P.denominator G hl hδ he hB hv hp hr hd' (half_pos hε)] with n h₁ h₂
  intro U R S a b x y w j h hw hR ho hj F
  unfold test
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (h₁ U R S a b x y w j h hw hR ho hj)
    (h₂ U R S a b x y w j h hw hR ho hj)).trans_eq ?_)
  ring

end Flows.Anosov.Relative
