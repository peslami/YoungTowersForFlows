import Flows.Billiards3D.Geometry.Incidence
import Flows.Billiards3D.Visits.VisitIntegrated
import Flows.Billiards3D.Exchange.Coded
import Flows.Billiards3D.Rectangles.LateTests

/-! # VisitLate -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {C lam β t : ℝ}

/-- The periodic motion on the offset section agrees
with the lifted observation at every nonnegative time. -/
theorem Block.observed (d : Block (periodic hT)) (p : d.I × d.J)
    (g : Phase T → ℝ) (ht : 0 ≤ t) :
    g ((Motion.flow hT).act t (d.point p)) =
      PairRates.observe (periodic hT) g (d.orbitAt p) t := by
  have he := flow_section hT ht (d.orbitAt p) 0
  change (Motion.flow hT).act t ((d.orbitAt p).point (periodic hT) 0) = _ at he
  rw [Block.orbit_point] at he
  exact congrArg g he

/-- The constants for Q8 work on every coded block
before choosing the center, exponent or minimum spacing. -/
theorem PairRates.late (h : PairRates T C lam) (hT : T.FiniteHorizon) :
    ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧
      ∀ {z : Orbit T} {β : ℝ} {n₀ N : ℕ} (d : Coded (periodic hT) z β n₀ N C lam),
        d.block.Q8 (Motion.flow hT) c B := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  let B := max (1+tailConstant C lam) (totalCost C lam d.L)
  have hB : 1+tailConstant C lam ≤ B := le_max_left _ _
  have hb : 1 ≤ B := le_trans (le_add_of_nonneg_right h.tail_positive.le) hB
  have hc : 0 < Flight.speed lam d.L :=
    div_pos h.positive (mul_pos (by norm_num) d.upper_pos)
  refine ⟨_,B,hc,hb,?_⟩
  intro z β n₀ N Q x y v
  let w := Q.block.orbitAt (x,y)
  let u := Q.block.orbitAt (x,v)
  have ha : Agree w u (Ici 0) := (Q.same_first (x,y) (x,v)).mp rfl
  have he : |forward w u 0| ≤ tailConstant C lam := by
    simpa using h.tail_bound ha 0
  refine ⟨he.trans (by linarith only [hB]),?_⟩
  intro g hg l t hl ht
  have hl' := zero_le_one.trans hl
  have hj : tailConstant C lam ≤ t-l := by
    linarith only [ht,mul_le_mul_of_nonneg_right hB hl',
      le_mul_of_one_le_right h.tail_positive.le hl]
  have hi := h.integrated ha hT (periodic hT) d hg hl' hj
  refine le_trans (le_of_eq ?_) (hi.trans ?_)
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith only [hl'] : -l ≤ l)] at hs
    have hx : 0 ≤ t+s := by linarith only [hj,hs.1,h.tail_positive]
    have hy : 0 ≤ t+s-Q.block.a x y v := by
      change 0 ≤ t+s-forward w u 0
      linarith only [hj,hs.1,(abs_le.mp he).2]
    dsimp only
    rw [Q.block.observed _ g hx,Q.block.observed _ g hy]
    rfl
  exact mul_le_mul (le_max_right _ _)
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (sub_le_sub_left (le_mul_of_one_le_left hl' hb) _) (neg_nonpos.mpr hc.le)))
    (exp_pos _).le (zero_le_one.trans hb)

end Flows.Billiards3D.Section
