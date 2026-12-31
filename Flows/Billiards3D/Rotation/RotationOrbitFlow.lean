import Flows.Billiards3D.Rotation.RotationOrbitPlane

/-! # The section observations follow a single physical orbit -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
variable (ha : T.Adm P) (hp : ‖velocity F g a u‖ = 1)
    (hc : Clear T P (front F τ g z a u,velocity F g a u)) (ht : |time τ z a u| ≤ P.sf)
include ha hp hc ht

/-- Section membership after the plane. -/
theorem state_section {n : ℕ} (hn : n ≠ 0) :
    state T P F τ g z a u n ∈ T.Sigma P.sf := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [state_step ha hp hc ht]
    by_cases h : n = 0
    · subst n
      have hq := hc.omega hp ht
      rw [show front F τ g z a u + time τ z a u • velocity F g a u = F.Q u
        from sub_add_cancel _ _] at hq
      exact ⟨_,MPos_subset_M (post_mem_MPos (ha.const.flight _ hq).1 hq.2.1),rfl⟩
    exact (ha.Fb_eq (ih h)).2

/-- Physical states at all indices. -/
theorem state_omega (n : ℕ) : state T P F τ g z a u n ∈ T.Omega := by
  by_cases hn : n = 0
  · subst n
    have hq := hc.omega hp ht
    rw [show front F τ g z a u + time τ z a u • velocity F g a u = F.Q u
      from sub_add_cancel _ _] at hq
    exact hq
  exact sigma_subset_Omega P.sf_pos.le (state_section ha hp hc ht hn)

omit hp hc ht in
/-- Arrival on the next section in phase space. -/
theorem projected_return (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.Omega) :
    (Motion.flow hT).act (T.tau1 x + P.sf) (Motion.project hT x) =
      Motion.project hT (T.Fb P.sf x) := by
  have hcol := (ha.const.flight _ hx).1
  have hn := ha.const.sep.not_colBy (MPos_subset_M (post_mem_MPos hcol hx.2.1))
    (show T.tau1 x + P.sf - T.tau1 x < P.τmin by linarith [P.sf_lt_τmin])
  rw [Motion.flow_lift hT _ hx,Motion.positive T (add_nonneg (T.tau1_nonneg _) P.sf_pos.le),
    flow_of_colBy (n := 0) (show T.ColBy x (T.tau1 x + P.sf) from
      ⟨hcol,le_add_of_nonneg_right P.sf_pos.le⟩) hn,add_sub_cancel_left]
  rfl

/-- Observation on the same orbit.
The time translation is independent of the moving arrival time.
The terminal observation is allowed to precede the section. -/
theorem same_orbit (hT : T.FiniteHorizon) (G : Motion.Phase T → ℝ) (n : ℕ) (t s : ℝ) :
    G ((Motion.flow hT).act (t - (arrivalAt T P F τ g z a u n + s))
      (Motion.project hT (state T P F τ g z a u n))) =
    G ((Motion.flow hT).act (t-s)
      (Motion.project hT (front F τ g z a u,velocity F g a u))) := by
  induction n with
  | zero =>
    have he : ClearSegment T (front F τ g z a u) (velocity F g a u) P.sf := hc
    have hm := he.observe hT hp (s := -time τ z a u) (by rwa [abs_neg])
      (t-(time τ z a u+s))
    rw [neg_smul,sub_neg_eq_add,show front F τ g z a u + time τ z a u • velocity F g a u =
      F.Q u from sub_add_cancel _ _,show t-(time τ z a u+s) - -time τ z a u = t-s by ring] at hm
    exact congrArg G hm
  | succ n ih =>
    rw [state_step ha hp hc ht,arrivalAt_succ,
      ← projected_return ha hT (state_omega ha hp hc ht n),← (Motion.flow hT).add]
    convert ih using 4
    ring

end Flows.Billiards3D.Front.Rotation
