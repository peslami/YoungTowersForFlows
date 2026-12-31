import Flows.Billiards3D.Visits.VisitModulus
import Flows.Billiards3D.Towers.JoinShiftIntegral
import Flows.Billiards3D.Towers.JoinPastMetric

/-! # The squared difference integrated from aligned past origins -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section
open Motion

variable {T : Table} {w u : Orbit T} {a b s t K lam : ℝ}

namespace Orbit

/-- Comparing the two readings away from the removed intervals. -/
theorem aligned_read (hT : T.FiniteHorizon) (d : Control T)
    (g : Phase T → ℝ) (hg : Framework.HolderControl g 1 1) (R : ℕ → ℝ)
    (h : ∀ n : ℕ, dist (w.point (periodic hT) (-(n:ℤ))) (u.point (periodic hT) (-(n:ℤ))) +
      |u.pastClock b t n - w.pastClock a t n| ≤ R n)
    (i : ℕ) (hs : s ∈ Ico (w.pastClock a t (i+1)) (w.pastClock a t i))
    (h₁ : s ∉ Icc (w.pastClock a t i - R i) (w.pastClock a t i + R i))
    (h₂ : s ∉ Icc (w.pastClock a t (i+1) - R (i+1)) (w.pastClock a t (i+1) + R (i+1))) :
    |g (evolve hT (s-t+a) (w.point (periodic hT) 0)) -
      g (evolve hT (s-t+b) (u.point (periodic hT) 0))|^2 ≤
      2*(1+d.L+offset T)*R (i+1) := by
  have hs' := past_interior (u := u) (b := b) hs
    (fun j => (le_add_of_nonneg_left dist_nonneg).trans (h j)) h₁ h₂
  obtain ⟨h₃,h₄,h₅⟩ := past_read w hT hs
  obtain ⟨h₆,h₇,h₈⟩ := past_read u hT hs'
  rw [h₅,h₈,mul_assoc]
  refine (PairRates.oscillation hg _ _).2.trans (mul_le_mul_of_nonneg_left
    ((past_distance hT d h₃ h₄ h₆ h₇).trans ?_) (by norm_num))
  have hp : 1 ≤ 1+d.L+offset T := by linarith only [d.upper_pos,offset_pos hT]
  rw [sub_sub_sub_cancel_left]
  exact (add_le_add le_rfl (le_mul_of_one_le_left (abs_nonneg _) hp)).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h _) (zero_le_one.trans hp))

end Orbit

namespace Block

variable {hT : T.FiniteHorizon} {A : Block (periodic hT)}

/-- Integrated past estimate in the section metric. -/
theorem aligned_section (D : Control T) (hq : A.Q2 lam K) (hl : 0 < lam) (hK : 1 ≤ K)
    (x x' : A.I) (y : A.J) (ha : a ≤ -offset T)
    (hb : b-a = A.b y x x') (ht : 1 ≤ t) (g : Phase T → ℝ) (hg : Framework.HolderControl g 1 1) :
    (∫ s in (0:ℝ)..1, |g (evolve hT (s-t+a) (A.point (x,y))) -
      g (evolve hT (s-t+b) (A.point (x',y)))|^2) ≤
      (2*(1+D.L+offset T) + 8*(1-exp (-lam))⁻¹)*K*dist (A.point (x,y)) (A.point (x',y)) := by
  let w := A.orbitAt (x,y)
  let u := A.orbitAt (x',y)
  let d := dist (A.point (x,y)) (A.point (x',y))
  let R := fun n : ℕ => K*exp (-lam*n)*d
  have h₀ : 0 ≤ d := dist_nonneg
  have h₁ := zero_lt_one.trans_le hK
  have hR (n : ℕ) : 0 ≤ R n := by unfold R; positivity
  obtain ⟨hs,hd⟩ := hq.2 y x x'
  have hc (n : ℕ) : dist (w.point (periodic hT) (-(n:ℤ))) (u.point (periodic hT) (-(n:ℤ))) +
      |u.pastClock b t n - w.pastClock a t n| ≤ R n := by
    rw [Orbit.pastClock_sub hs hb,abs_neg]
    exact hd n
  obtain ⟨N,hN⟩ := w.pastClock_index D ha ht
  have hD := D.upper_pos
  have ho := offset_pos hT
  let L := 2*(1+D.L+offset T)
  have hL : 0 < L := by unfold L; positivity
  refine le_trans (Flight.integral_pulses (w.pastClock a t) R N _ (D := L*(K*d))
    (by positivity) hR (fun _ => sq_nonneg _) (fun _ => (PairRates.oscillation hg _ _).1) ?_) ?_
  · intro s hs' h
    obtain ⟨i,hi,hi'⟩ := hN s hs'
    have hr : R (i+1) ≤ K*d := by
      unfold R
      apply mul_le_mul_of_nonneg_right _ h₀
      exact mul_le_of_le_one_right h₁.le
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (by positivity)))
    have hh := Orbit.aligned_read hT D g hg R hc i hi' (h _ hi.le) (h _ hi)
    unfold w u at hh
    rw [orbit_point,orbit_point] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hr hL.le)
  have hgeo := hasSum_geometric_of_lt_one (exp_pos (-lam)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hl))
  have hsum : (∑ i ∈ Finset.range (N+1), 8*R i) ≤ 8*K*d*(1-exp (-lam))⁻¹ := by
    have hh := hgeo.mul_left (8*K*d)
    refine le_trans ?_ ((hh.summable.sum_le_tsum (Finset.range (N+1))
      (fun i _ => by positivity)).trans_eq hh.tsum_eq)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← exp_nat_mul]
    unfold R
    exact le_of_eq (by rw [mul_comm (i:ℝ)]; ring)
  exact (add_le_add le_rfl hsum).trans_eq (by unfold L d; ring)

end Block
end Flows.Billiards3D.Section
