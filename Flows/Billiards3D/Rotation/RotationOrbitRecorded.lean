import Flows.Billiards3D.Rotation.RotationOrbitFlow

/-! # Identifying the indexed reflections in the physical trajectory -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}

/-- Signed change of the initial clock.
The incoming positions agree at the first contact, so the difference
of the flight times is exactly the displacement along the common ray. -/
theorem Clear.plane_clock {q p : E3} {v : ℝ}
    (hc : Clear T P (q,p)) (ha : T.Adm P) (hp : ‖p‖ = 1) (hv : |v| ≤ P.sf) :
    T.F (q+v • p,p) = T.F (q,p) ∧ v + T.tau1 (q+v • p,p) = T.tau1 (q,p) := by
  have hz : |(0:ℝ)| ≤ P.sf := by simpa using P.sf_pos.le
  have hq : (q,p) ∈ T.Omega := by simpa using hc.omega hp hz
  have hF : T.F (q+v • p,p) = T.F (q,p) := by
    simpa only [Table.F,zero_smul,add_zero] using hc.post ha hp hv hz
  have h₁ := (ha.const.flight _ (hc.omega hp hv)).1
  have h₂ := (ha.const.flight _ hq).1
  have h := congrArg Prod.fst (incoming_eq h₁ h₂ hF)
  change q+v • p+T.tau1 (q+v • p,p) • p = q+T.tau1 (q,p) • p at h
  rw [add_assoc,← add_smul] at h
  exact ⟨hF,smul_left_injective ℝ (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero))
    (add_left_cancel h)⟩

variable (ha : T.Adm P) (hp : ‖velocity F g a u‖ = 1)
    (hc : Clear T P (front F τ g z a u,velocity F g a u)) (ht : |time τ z a u| ≤ P.sf)
include ha hp hc ht

/-- Impact state and absolute time.
The first plane time may be negative. The index of its next collision
is always one when counted from the rotated front. -/
theorem next_impact (n : ℕ) :
    let X := (front F τ g z a u,velocity F g a u)
    T.F (state T P F τ g z a u n) = T.F^[n+1] X ∧
    arrivalAt T P F τ g z a u n + T.tau1 (state T P F τ g z a u n) =
      T.cTime X (n+1) := by
  intro X
  induction n with
  | zero =>
    have h₀ := hc.plane_clock ha hp ht
    rw [show front F τ g z a u + time τ z a u • velocity F g a u = F.Q u
      from sub_add_cancel _ _] at h₀
    simpa only [state,ite_true,arrivalAt_zero,Function.iterate_one,cTime,
      Function.iterate_zero,id_eq,zero_add] using h₀
  | succ n ih =>
    let x := state T P F τ g z a u n
    have hx : x ∈ T.Omega := state_omega ha hp hc ht n
    have hm : T.F x ∈ T.MPos := post_mem_MPos (ha.const.flight _ hx).1 hx.2.1
    have hf : T.Fb P.sf x = flow0 P.sf (T.F x) :=
      ha.const.sep.flow_eq P.sf_lt_τmin (MPos_subset_M hm)
    have hn := ha.const.sep.not_colBy (MPos_subset_M hm) P.sf_lt_τmin
    have hF : T.F (flow0 P.sf (T.F x)) = T.F (T.F x) :=
      post_flow0 P.sf_pos.le hn (ha.hasCol hm)
    rw [state_step ha hp hc ht,arrivalAt_succ,ih.2,hf,hF,
      tau1_flow0 P.sf_pos.le hn (ha.hasCol hm),show T.F x = _ from ih.1,
      Function.iterate_succ_apply' T.F (n+1),show T.cTime X (n+1+1) = T.cTime X (n+1) + T.tau1 (T.F^[n+1] X) from rfl]
    exact ⟨rfl,by ring⟩

end Flows.Billiards3D.Front.Rotation
