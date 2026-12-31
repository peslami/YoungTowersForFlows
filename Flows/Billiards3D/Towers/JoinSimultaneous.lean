import Flows.Billiards3D.Towers.JoinPositiveTimes
import Flows.Billiards3D.Towers.JoinOrigins
import Flows.Billiards3D.Visits.VisitTravel

/-! # Flow identities for returns to the two shifted origins -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {L γ : ℝ} {k : ℕ}

/-- The same elapsed time from the shifted section. -/
theorem Orbit.section_arrival (w : Orbit T) (hT : T.FiniteHorizon) (n : ℕ) :
    (flow hT).act (w.elapsed n) (w.point (periodic hT) 0) = w.point (periodic hT) n := by
  change _ = project hT (w.atSection n)
  rw [flow_section hT (w.elapsed_nonneg n),Orbit.atSection,
    ← Table.flow_add_of_finiteHorizon hT (w.v_unit _) (offset_pos hT).le (w.elapsed_nonneg n),
    add_comm (offset T),Table.flow_add_of_finiteHorizon hT (w.v_unit _) (w.elapsed_nonneg n)
      (offset_pos hT).le,w.arrive hT]
  rfl

namespace Block
variable (A : Block (periodic hT)) (R : Steps (periodic hT))

/-- Change of origins at the two endpoints. -/
theorem shift_return (p q : A.I × A.J) {n : ℕ} (h : A.point q =
    (A.orbitAt p).point (periodic hT) n) (s t : ℝ) :
    (flow hT).act ((A.orbitAt p).elapsed n + t - s) ((flow hT).act s (A.point p)) =
      (flow hT).act t (A.point q) := by
  have he := (A.orbitAt p).section_arrival hT n
  rw [A.orbit_point,← h] at he
  rw [← (flow hT).add,sub_add_cancel,← he,
    ← (flow hT).add,add_comm]

/-- The two return identities and their time difference.
The formulas hold even when the orbit is periodic. -/
theorem two_returns (h₂ : A.Q2 γ L) (h₃ : A.Spaced k)
    (u : A.I) (v : A.J) (U : ℝ) (p : A.I × A.J) (hp : 1 ≤ A.hit R.prev p) :
    let q := A.revisit R.prev p
    let φ := fun a : A.I × A.J => A.a a.1 v a.2 - (A.b a.2 u a.1 - U)
    A.unstable u U p.1 p.2 ∈ domain T ∧
    A.stable v p.1 p.2 = (flow hT).act (φ p) (A.unstable u U p.1 p.2) ∧
    A.revisit R.next q = p ∧
    (flow hT).act (A.futureTime R v q.1) (A.stable v q.1 q.2) = A.stable v p.1 p.2 ∧
    (flow hT).act (A.pastTime R u U p.2) (A.unstable u U q.1 q.2) = A.unstable u U p.1 p.2 ∧
    A.futureTime R v q.1 = A.pastTime R u U p.2 + φ p - φ q := by
  obtain ⟨hn,hq⟩ := A.revisit_inv R.prev_maps R.next_prev hp
  have ht := A.return_forward R hp
  refine ⟨?_,?_,hq,?_,?_,A.time_identity R hT h₂ h₃ u v U p hp⟩
  · rw [unstable,flow_eq hT _ (A.point_domain _)]
    exact evolve_maps hT _ (A.point_domain p)
  · unfold stable unstable
    rw [← (flow hT).add,sub_add_cancel]
  · have ha : 1 ≤ A.hit R.next (A.revisit R.prev p) := hn.symm ▸ hp
    rw [A.futureTime_eq R hT h₂ h₃ v _ ha,hn,hq]
    exact A.shift_return _ _ ht _ _
  rw [A.pastTime_eq R hT h₂ h₃ u U _ hp]
  exact A.shift_return _ _ ht _ _

end Block
end Flows.Billiards3D.Section
