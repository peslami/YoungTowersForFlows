import Flows.Billiards3D.Visits.VisitResidual
import Flows.Billiards3D.Visits.VisitBand

/-! # VisitInterior -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.PairRates
variable {T : Table} {w u : Orbit T} {i : ℕ} {C lam t s : ℝ}

/-- The time in the integration variable at which
the comparison trajectory starts a flight. -/
def start (u : Orbit T) (t : ℝ) (i : ℕ) := u.elapsed i - offset T - t

/-- Away from the two end intervals the two trajectories
are on flights with the same index. -/
theorem interior (h : PairRates T C lam) (ha : Agree w u (Ici 0))
    (hl : start u t i + tailConstant C lam * exp (-lam*i) < s)
    (hr : s < start u t (i+1) - tailConstant C lam * exp (-lam*i)) :
    offset T+(t+s-forward w u 0) ∈ Ico (w.elapsed i) (w.elapsed (i+1)) := by
  have he := abs_le.mp (h.tail_bound ha i)
  have hf := abs_le.mp (h.tail_bound ha (i+1))
  have hx : tailConstant C lam * exp (-lam*((i:ℝ)+1)) ≤
      tailConstant C lam * exp (-lam*i) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h.positive]))
      h.tail_positive.le
  rw [Nat.cast_add,Nat.cast_one] at hf
  unfold start at hl hr
  exact ⟨by linarith only [he.2,hl,Orbit.residual h ha i],
    by linarith only [hf.1,hx,hr,Orbit.residual h ha (i+1)]⟩

end Flows.Billiards3D.Section.PairRates
