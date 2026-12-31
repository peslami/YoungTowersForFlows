import Flows.Billiards3D.Transport.EndLocalExtension

/-! # Derivative of a moving-section branch -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Free tangent at a transverse impact.
A simultaneous translation in space and time does not change
the next section point or its absolute time. -/
theorem branch_zero (j : Hit o r a.1) (hr : 0 < r) (hi : ⟪a.1.2,j.normal⟫ < 0)
    (s : ℝ) : fderiv ℝ (branch o r s) a ((a.1.2,0),1) = 0 := by
  have hp : (branch o r s a).1.2 = reflOp j.normal a.1.2 :=
    (j.pout_eq hr (j.colDisc_pos hr hi).2).symm
  rw [branch_deriv j hr hi,hp,(j.fderiv_colTime hr hi).2,(j.fderiv_flowOne hr hi _).2]
  simp only [dPhiOne,dpOne,smul_zero,add_zero,projOp_self hi.ne,map_zero,real_inner_comm j.normal,
    neg_div,div_self (show ⟪j.normal,a.1.2⟫ ≠ 0 by rw [real_inner_comm]; exact hi.ne),
    neg_one_smul,add_neg_cancel]

variable {i : Fin T.k} {z : Fin 3 → ℤ}

/-- Agreement with the actual return. -/
theorem branch_return (ha : T.Adm P) (hx : a.1 ∈ T.Omega)
    (hc : T.IsCol a.1 i z (T.tau1 a.1)) :
    branch (T.ctr i z) (T.radius i) P.sf a = (T.Fb P.sf a.1,a.2+T.tau1 a.1+P.sf) := by
  let hj := hit hc
  have hp := hc.vel_ne
  have hh := MPos_subset_M (post_mem_MPos (ha.const.flight _ hx).1 hx.2.1)
  rw [branch,← hj.τ_eq_colTime (T.radius_pos _) hp,← hj.state_eq_flowOne (T.radius_pos _) hp,
    Fb,F,ha.const.sep.flow_eq P.sf_lt_τmin hh,post_eq hc]
  simp [hj,Hit.state,flow0]

/-- Branch independence of the derivative.
Any hit at the first collision time uses the same lifted obstacle. -/
theorem branch_agree (hc : T.IsCol a.1 i z (T.tau1 a.1))
    (k : Fin T.k) (w : Fin 3 → ℤ) (j : Hit (T.ctr k w) (T.radius k) a.1)
    (hj : j.τ = T.tau1 a.1) (s : ℝ) (v : X) :
    ∃ u : ℝ, fderiv ℝ (branch (T.ctr i z) (T.radius i) s) a (v,0) =
      (fderiv ℝ (flowOne (T.ctr k w) (T.radius k) (j.τ+s)) a.1 v,0) +
        u • (((branch (T.ctr i z) (T.radius i) s a).1.2,0),1) := by
  have hv := j.on_sphere
  rw [hj] at hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (obstacle_unique hc.2.1 hv)
  rw [hj,← hit_τ hc]
  exact ⟨_, branch_deriv (hit hc) (T.radius_pos _) hc.inner_normal_neg s (v,0)⟩

end Flows.Billiards3D.Front.EndLocal
