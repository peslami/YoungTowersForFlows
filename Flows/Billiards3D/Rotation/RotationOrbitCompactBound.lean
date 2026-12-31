import Flows.Billiards3D.Rotation.RotationOrbitCompact

/-! # Uniform bounds at a fixed collision index -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {t σ e θ ε : ℝ} {n : ℕ} {x : X}

/-- Retained reflection on the next section.
The cosine after reflection is the negative of the incoming signed cosine. -/
theorem retained_section (ha : T.Adm P) (hd : 0 < d) (he : 0 < e) (hw : θ ∈ Ioo (0:ℝ) 1)
    (h₀ : width d e θ 0 ≤ P.κ^2) (hx : x ∈ T.Omega)
    (hk : globalCut T P (width d e θ n) x ≠ 0) :
    previous P (T.Fb P.sf x) ∈ T.MPos ∧
    width d e θ (n+1) ≤ ⟪(T.Fb P.sf x).2,T.nrm (previous P (T.Fb P.sf x)).1⟫ := by
  obtain ⟨hc,ht⟩ := ha.const.flight x hx
  have hm : T.F x ∈ T.MPos := post_mem_MPos hc hx.2.1
  have hb : T.Fb P.sf x = flow0 P.sf (T.F x) :=
    ha.const.sep.flow_eq P.sf_lt_τmin (MPos_subset_M hm)
  have hy : previous P (T.Fb P.sf x) = T.F x := by rw [hb]; simp [flow0,previous]
  rw [hy,hb]
  refine ⟨hm,?_⟩
  change width d e θ (n+1) ≤ ⟪(T.F x).2,T.nrm (T.F x).1⟫
  obtain ⟨i,w,hi⟩ := isCol_tau1 hc
  rw [← inner_star (MPos_subset_M hm),star_F hc,inner_neg_left,nrm_eq hi.2.1]
  exact width_control ha hd he hw h₀ n hx.2.1 (hit hi) ht hk

/-- Displacement on one step from either section. -/
theorem return_norm (ha : T.Adm P) (hx : x ∈ T.Omega) :
    ‖(T.Fb P.sf x).1‖ ≤ ‖x.1‖ + (P.τmax+P.sf) := by
  obtain ⟨hc,ht⟩ := ha.const.flight x hx
  have hm : T.F x ∈ T.MPos := post_mem_MPos hc hx.2.1
  rw [Fb,ha.const.sep.flow_eq P.sf_lt_τmin (MPos_subset_M hm)]
  refine (norm_add_le (T.F x).1 (P.sf • (T.F x).2)).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos P.sf_pos,hm.1,mul_one,← add_assoc]
  apply add_le_add_left
  rw [F_eq hc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (T.tau1_nonneg _),hx.2.1,mul_one]
  exact add_le_add_right ht _

variable (ha : T.Adm P) (hp : ‖velocity F g a u‖ = 1)
    (hc : Clear T P (front F τ g z a u,velocity F g a u)) (ht : |time τ z a u| ≤ P.sf)
include ha hp hc ht

/-- The position and clock grow at most linearly. -/
theorem orbit_bound (n : ℕ) :
    ‖(state T P F τ g z a u n).1‖ ≤ ‖F.Q u‖ + n*(P.τmax+P.sf) ∧
    |arrivalAt T P F τ g z a u n| ≤ P.sf + n*(P.τmax+P.sf) := by
  induction n with
  | zero => simpa [state,arrivalAt_zero] using ht
  | succ n ih =>
    have hx := state_omega ha hp hc ht n
    rw [state_step ha hp hc ht,arrivalAt_succ,Nat.cast_succ,add_mul,one_mul]
    constructor
    · exact (return_norm ha hx).trans ((add_le_add_left ih.1 _).trans_eq (add_assoc _ _ _))
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos P.sf_pos]
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    rw [abs_of_nonneg (T.tau1_nonneg _)]
    linarith only [ih.2,(ha.const.flight _ hx).2]

/-- One bounded region for all tilts and time shifts. -/
theorem orbit_ball (hu : u ∈ ball z d) {s : ℝ} (hs : |s| ≤ d) (n : ℕ) :
    (state T P F τ g z a u n,arrivalAt T P F τ g z a u n+s) ∈ closedBall (0:J)
      (‖F.Q z‖ + d + 1 + P.sf + n*(P.τmax+P.sf)) := by
  have hq : ‖F.Q u‖ ≤ ‖F.Q z‖ + d := by
    rw [add_comm]
    apply (norm_le_norm_sub_add (F.Q u) (F.Q z)).trans
    rw [Plane.Q,Plane.Q,add_sub_add_left_eq_sub,← map_sub,F.E.norm_map,← dist_eq_norm]
    exact add_le_add_left (mem_ball.mp hu).le _
  obtain ⟨h₁,h₂⟩ := orbit_bound ha hp hc ht n
  have hn := (state_omega ha hp hc ht n).2.1
  rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def,hn,Real.norm_eq_abs]
  have hd := (abs_nonneg s).trans hs
  have hf := P.sf_pos
  have hv := P.τmax_pos
  refine max_le (max_le ?_ ?_) ?_
  · linarith
  · exact le_add_of_le_of_nonneg (by linarith [norm_nonneg (F.Q z)]) (by positivity)
  exact (abs_add_le _ _).trans (by linarith [norm_nonneg (F.Q z)])

end Flows.Billiards3D.Front.Rotation
