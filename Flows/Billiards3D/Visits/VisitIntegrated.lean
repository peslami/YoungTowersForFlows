import Flows.Billiards3D.Visits.VisitObserve
import Flows.Billiards3D.Visits.VisitTotal

/-! # VisitIntegrated -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.PairRates
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u : Orbit T} {C lam t l : ℝ} {g : M → ℝ}

/-- Total constant from the flight and the two
end intervals after summing the geometric series. -/
def totalCost (C lam L : ℝ) :=
  Flight.cost lam (L*(2*((1+L)*C+tailConstant C lam))+8*tailConstant C lam)

/-- Integrated estimate in lifted coordinates. -/
theorem integrated (h : PairRates T C lam) (ha : Agree w u (Ici 0))
    (hT : T.FiniteHorizon) (S : Projection T M) (d : Control T) (hg : Framework.HolderControl g 1 1)
    (hl : 0 ≤ l) (ht : tailConstant C lam ≤ t-l) :
    (∫ s in -l..l, |observe S g u (t+s) - observe S g w (t+s-forward w u 0)|^2) ≤
      totalCost C lam d.L * exp (-Flight.speed lam d.L * (t-l)) := by
  have hp := h.tail_positive
  have hc := h.one
  have hm := d.upper_pos
  have hd := d.gap.1
  have ho := offset_pos hT
  obtain ⟨N,hN⟩ := exists_nat_gt ((offset T+(t+l))/d.δ)
  rw [div_lt_iff₀ hd] at hN
  unfold totalCost
  refine Flight.total h.positive hm hp.le (by positivity) hl (start u t) ?_ ?_
    _ (fun _ => sq_nonneg _) N ?_
  · intro i
    unfold start
    rw [Orbit.elapsed_succ]
    linarith only [u.length_pos i]
  · intro i
    unfold start
    rw [Orbit.elapsed_succ]
    linarith only [d.upper u i]
  intro s hs
  have hv := h.tail_bound ha 0
  rw [Nat.cast_zero,mul_zero,exp_zero,mul_one] at hv
  have h₁ : 0 ≤ t+s := by linarith only [hp,ht,hs.1]
  have h₂ : 0 ≤ t+s-forward w u 0 := by linarith only [ht,hs.1,(abs_le.mp hv).2]
  obtain ⟨i,hi⟩ := u.flight_index d (add_nonneg ho.le h₁)
  refine ⟨i,?_,?_,h.one_flight ha hT S d hg h₁ h₂ hi⟩
  · have hlt : (i:ℝ)*d.δ < N*d.δ := by
      linarith only [(u.elapsed_bounds d i).1,hi.1,hs.2,hN]
    exact_mod_cast lt_of_mul_lt_mul_right hlt hd.le
  have hu := (u.elapsed_bounds d (i+1)).2
  rw [Nat.cast_add,Nat.cast_one] at hu
  linarith only [ho,hs.1,hi.2,hu]

end Flows.Billiards3D.Section.PairRates
