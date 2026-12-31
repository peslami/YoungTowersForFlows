import Flows.Billiards3D.Visits.VisitInterior

/-! # VisitObserve -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.PairRates
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u : Orbit T} {i : ℕ} {C lam t s : ℝ} {g : M → ℝ}

omit [MeasurableSpace M] in
/-- The squared oscillation of a unit Lipschitz test
is bounded both by four and by twice the distance. -/
theorem oscillation (hg : Framework.HolderControl g 1 1) (x y : M) :
    |g x - g y|^2 ≤ 4 ∧ |g x - g y|^2 ≤ 2*dist x y := by
  have hf (p : M) : |g p| ≤ 1 := by simpa using hg.bound p
  have h : |g x - g y| ≤ 2 := (abs_sub _ _).trans (by linarith only [hf x,hf y])
  have hl : |g x - g y| ≤ dist x y := by simpa using hg.variation x y
  exact ⟨(pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num),
    by rw [sq]; exact mul_le_mul h hl (abs_nonneg _) (by norm_num)⟩

/-- Observation along the lifted trajectory
starting at the offset section. -/
def observe (S : Projection T M) (g : M → ℝ) (w : Orbit T) (t : ℝ) :=
  g (S.project (T.flow t (w.atSection 0)))

/-- Compare the observations on one flight. -/
theorem one_flight (h : PairRates T C lam) (ha : Agree w u (Ici 0))
    (hT : T.FiniteHorizon) (S : Projection T M) (d : Control T) (hg : Framework.HolderControl g 1 1)
    (ht : 0 ≤ t+s) (hr : 0 ≤ t+s-forward w u 0)
    (hu : offset T+(t+s) ∈ Ico (u.elapsed i) (u.elapsed (i+1))) :
    |observe S g u (t+s) - observe S g w (t+s-forward w u 0)|^2 ≤
      Flight.band (start u t i) (start u t (i+1)) (tailConstant C lam)
        (2*((1+d.L)*C+tailConstant C lam)) (exp (-lam*i)) s := by
  have hl := d.upper_pos
  have hc := h.one
  have hp := h.tail_positive
  have hs : s ∈ Ico (start u t i) (start u t (i+1)) := by
    unfold start
    exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  unfold observe
  apply Flight.band_bound hs (by positivity) (exp_pos _).le (oscillation hg _ _).1
  intro h₁ h₂
  rw [mul_assoc]
  exact (oscillation hg _ _).2.trans (mul_le_mul_of_nonneg_left
    (h.travel_bound ha hT S d ht hr hu (h.interior ha h₁ h₂)) (by norm_num))

end Flows.Billiards3D.Section.PairRates
