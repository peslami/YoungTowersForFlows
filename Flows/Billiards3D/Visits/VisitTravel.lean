import Flows.Billiards3D.Visits.VisitElapsed
import Flows.Billiards3D.Exchange.Metric
import Flows.Billiards3D.Flow.TimeReverse

/-! # VisitTravel -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u : Orbit T} {i : ℕ} {t r : ℝ}

/-- At the exact arrival time the lifted motion has
already reflected at the new ball. -/
theorem arrive (w : Orbit T) (hT : T.FiniteHorizon) (n : ℕ) :
    T.flow (w.elapsed n) (w.col 0) = w.col n := by
  induction n with
  | zero => simp [elapsed,Table.flow_zero]
  | succ n ih =>
    rw [elapsed_succ,Table.flow_add_of_finiteHorizon hT (w.v_unit _)
      (w.elapsed_nonneg _) (w.length_pos _).le,ih,Nat.cast_succ,← w.step]
    exact Motion.at_first (w.hit _)

/-- Move from the shifted section for a nonnegative
time and then read the remaining free flight in collision coordinates. -/
theorem travel (hT : T.FiniteHorizon) (ht : 0 ≤ t)
    (hi : offset T+t ∈ Ico (w.elapsed i) (w.elapsed (i+1))) :
    T.flow t (w.atSection 0) = flow0 (offset T+t-w.elapsed i) (w.col i) := by
  have hr := sub_nonneg.mpr hi.1
  have hs := hi.2
  rw [elapsed_succ] at hs
  have hl : offset T+t-w.elapsed i < w.length i := by linarith only [hs]
  rw [atSection,← Table.flow_add_of_finiteHorizon hT (w.v_unit _) (offset_pos hT).le ht]
  have hx := Table.flow_add_of_finiteHorizon hT (x := w.col 0) (w.v_unit 0)
    (w.elapsed_nonneg i) hr
  rw [show w.elapsed i+(offset T+t-w.elapsed i) = offset T+t by abel,arrive _ hT] at hx
  rw [hx,Table.flow_eq_flow0 (fun h => hl.not_ge h.2)]

end Flows.Billiards3D.Section.Orbit
