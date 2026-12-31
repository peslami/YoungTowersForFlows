import Flows.Billiards3D.Endpoints.Gain

/-! # Differentiation on a prescribed finite itinerary.
The roots of the collision equations use the incoming branch -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} (z : Orbit T) (i : ℤ)

/-- A fixed list of target balls.
The ambient extension uses the smaller root on each target. -/
def center := T.ctr (z.ball i).1 (z.ball i).2

/-- Arrival. -/
def arrival (x : E3 × E3) : E3 × E3 :=
  (colPoint (center z (i+1)) (z.radius (i+1)) x,
    colVel (center z (i+1)) (z.radius (i+1)) x)

/-- Route. -/
def route : ℕ → (E3 × E3) → E3 × E3
  | 0 => id
  | n+1 => arrival z (i+n) ∘ route n

/-- Contact. -/
def contact : Hit (center z (i+1)) (z.radius (i+1)) (z.col i) where
  τ := z.length i
  τ_nonneg := (z.length_pos i).le
  on_sphere := by
    change ‖z.q i + z.length i • z.v i - _‖ = _
    rw [← z.flight]
    exact z.radial_norm _
  incoming := by
    change ⟪z.v i,(z.radius (i+1))⁻¹ • (z.q i + z.length i • z.v i - _)⟫ ≤ _
    rw [← z.flight]
    change ⟪z.v i,z.normal (i+1)⟫ ≤ _
    rw [z.incoming_cosine]
    exact (neg_lt_zero.mpr (z.cosine_pos _)).le

/-- Contact point. -/
theorem contact_point : (contact z i).point = z.q (i+1) := (z.flight i).symm

/-- Contact normal. -/
theorem contact_normal : (contact z i).normal = z.normal (i+1) := by
  rw [Hit.normal,contact_point]
  rfl

/-- Contact pout. -/
theorem contact_pout : (contact z i).pout = z.v (i+1) := by
  rw [Hit.pout,contact_normal,z.incoming]
  rfl

/-- Contact strict. -/
theorem contact_strict : ⟪(z.col i).2,(contact z i).normal⟫ < 0 := by
  rw [contact_normal]
  change ⟪z.v i,z.normal (i+1)⟫ < 0
  rw [z.incoming_cosine]
  exact neg_lt_zero.mpr (z.cosine_pos _)

/-- Arrival col. -/
theorem arrival_col : arrival z i (z.col i) = z.col (i+1) := by
  have hr := z.radius_pos (i+1)
  have hp := ((contact z i).colDisc_pos hr (contact_strict z i)).2
  rw [arrival,← (contact z i).point_eq hr hp,← (contact z i).pout_eq hr hp,
    contact_point,contact_pout]
  rfl

/-- Route col. -/
theorem route_col (n : ℕ) : route z i n (z.col i) = z.col (i+n) := by
  induction n with
  | zero => simp [route]
  | succ n ih => rw [route,Function.comp_apply,ih,arrival_col,Nat.cast_succ,← add_assoc]

/-- Route same. -/
theorem route_same (w : Orbit T) (n : ℕ) (h : ∀ j ∈ Ioc i (i+n), z.ball j = w.ball j) :
    route z i n = route w i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [route,route,ih (fun j hj => h j ⟨hj.1,hj.2.trans (by omega)⟩)]
    have hb := h (i+n+1) ⟨by omega,by omega⟩
    funext x
    simp only [Function.comp_apply,arrival,center,Orbit.radius,hb]

/-- Arrival diff. -/
theorem arrival_diff : DifferentiableAt ℝ (arrival z i) (z.col i) :=
  ((contact z i).fderiv_colPoint (z.radius_pos _) (contact_strict z i)).1.prodMk
    ((contact z i).fderiv_colVel (z.radius_pos _) (contact_strict z i)).1

/-- Route diff. -/
theorem route_diff (n : ℕ) : DifferentiableAt ℝ (route z i n) (z.col i) := by
  induction n with
  | zero => exact differentiableAt_id
  | succ n ih =>
    rw [route]
    exact DifferentiableAt.comp _ (by rw [route_col]; exact arrival_diff _ _) ih

/-- Arrival deriv. -/
theorem arrival_deriv (u : E3 × E3) :
    let x := projOp (z.normal (i+1)) (z.v i) (u.1 + z.length i • u.2)
    fderiv ℝ (arrival z i) (z.col i) u =
      (x,rho z (i+1) u.2 - (2 * ⟪z.v i,z.normal (i+1)⟫) •
        projAdjOp (z.normal (i+1)) (z.v (i+1)) (curvOp (z.radius (i+1))⁻¹ (z.normal (i+1)) x)) := by
  obtain ⟨hq,hq'⟩ := (contact z i).fderiv_colPoint (z.radius_pos _) (contact_strict z i)
  obtain ⟨hv,hv'⟩ := (contact z i).fderiv_colVel (z.radius_pos _) (contact_strict z i)
  intro x
  unfold arrival
  rw [hq.fderiv_prodMk hv,ContinuousLinearMap.prod_apply,hq',hv',contact_normal,contact_pout,
    rho,reflect_apply,real_inner_comm u.2 (z.normal (i+1))]
  rfl

/-- Arrival tangent. -/
theorem arrival_tangent (u : E3 × E3) :
    ⟪z.normal (i+1),(fderiv ℝ (arrival z i) (z.col i) u).1⟫ = 0 := by
  rw [real_inner_comm,arrival_deriv]
  exact inner_projOp_normal (by rw [z.incoming_cosine]; exact neg_ne_zero.mpr (z.cosine_pos _).ne') _

/-- The position derivative projected to the outgoing transverse plane. -/
theorem arrival_position (u : E3 × E3) (hu : ⟪z.v i,u.2⟫ = 0) :
    transverse (z.v (i+1)) (fderiv ℝ (arrival z i) (z.col i) u).1 =
      rho z (i+1) (transverse (z.v i) u.1 + z.length i • u.2) := by
  let x := (fderiv ℝ (arrival z i) (z.col i) u).1
  have h := projected_chord z i x
  rw [show ⟪z.normal (i+1),x⟫ = 0 from arrival_tangent z i u,abs_zero,mul_zero] at h
  have h₁ := sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have h₂ : transverse (z.v i) x = transverse (z.v i) u.1 + z.length i • u.2 := by
    unfold x
    rw [arrival_deriv]
    dsimp only
    rw [projOp_apply,transverse.sub,transverse.smul _ _ (_/_),
      transverse.self (z.v_unit i),smul_zero,sub_zero,transverse.add,transverse.smul,
      show transverse (z.v i) u.2 = u.2 by rw [transverse,hu,zero_smul,sub_zero]]
  rw [← h₂,← h₁,rho,reflect_twice (z.normal_unit _)]

/-- Jump projection. -/
theorem jump_projection (x : E3) (hx : ⟪z.normal i,x⟫ = 0) :
    (2*z.cosine i) •
      projAdjOp (z.normal i) (z.v i) (curvOp (z.radius i)⁻¹ (z.normal i) x) =
      J z i (transverse (z.v i) x) := by
  have hc := z.cosine_pos i
  rw [projected_jump,hx,mul_zero,zero_smul,add_zero,curvOp_apply,hx,zero_smul,sub_zero,
    projAdjOp_apply,real_inner_smul_left,real_inner_comm (z.v i) x,
    show ⟪z.v i,z.normal i⟫ = z.cosine i from rfl,smul_sub,smul_smul,smul_smul]
  congr 2
  field_simp


/-- Velocity derivative in the outgoing transverse plane. -/
theorem arrival_velocity (u : E3 × E3) :
    (fderiv ℝ (arrival z i) (z.col i) u).2 = rho z (i+1) u.2 +
      J z (i+1) (transverse (z.v (i+1)) (fderiv ℝ (arrival z i) (z.col i) u).1) := by
  rw [← jump_projection _ _ _ (arrival_tangent z i u),arrival_deriv,z.incoming_cosine,
    mul_neg,neg_smul,sub_neg_eq_add]

/-- Arrival perp. -/
theorem arrival_perp (u : E3 × E3) (hu : ⟪z.v i,u.2⟫ = 0) :
    ⟪z.v (i+1),(fderiv ℝ (arrival z i) (z.col i) u).2⟫ = 0 := by
  rw [arrival_velocity,inner_add_right,across_rho z i _ hu,zero_add,← J_symm,J_velocity,
    real_inner_smul_left,plane_range (z.v_unit _),mul_zero]

/-- Route succ. -/
theorem route_succ (n : ℕ) (u : E3 × E3) :
    fderiv ℝ (route z i (n+1)) (z.col i) u =
    fderiv ℝ (arrival z (i+n)) (z.col (i+n)) (fderiv ℝ (route z i n) (z.col i) u) := by
  rw [route,fderiv_comp _ (by rw [route_col]; exact arrival_diff _ _) (route_diff _ _ _),
    route_col,ContinuousLinearMap.comp_apply]

/-- Route tangent. -/
theorem route_tangent (n : ℕ) (u : E3 × E3) :
    ⟪z.normal (i+n+1),(fderiv ℝ (route z i (n+1)) (z.col i) u).1⟫ = 0 := by
  rw [route_succ]
  exact arrival_tangent _ _ _

/-- The projected derivative is the linearized motion. -/
theorem route_motion (n : ℕ) (u : E3 × E3) (hu : ⟪z.v i,u.2⟫ = 0) :
    let w := fderiv ℝ (route z i n) (z.col i) u
    ⟪z.v (i+n),w.2⟫ = 0 ∧
    (transverse (z.v (i+n)) w.1,w.2) = motion z i n (transverse (z.v i) u.1) u.2 := by
  induction n with
  | zero => simpa only [route,fderiv_id,Nat.cast_zero,add_zero,ContinuousLinearMap.id_apply,
      motion,and_true] using hu
  | succ n ih =>
    dsimp only at ih ⊢
    rw [route_succ,Nat.cast_succ,← add_assoc]
    refine ⟨arrival_perp _ _ _ ih.1,?_⟩
    rw [motion_succ,← ih.2,arrival_velocity,arrival_position _ _ _ ih.1]


/-- The terminal position at fixed initial position.
The variable is the initial velocity, in ambient coordinates. -/
def terminal (n : ℕ) (v : E3) := (route z i (n+1) (z.q i,v)).1

/-- Terminal eq. -/
theorem terminal_eq (n : ℕ) : terminal z i n (z.v i) = z.q (i+n+1) := by
  change (route z i (n+1) (z.col i)).1 = _
  rw [route_col,Nat.cast_succ,← add_assoc]
  rfl

/-- Terminal same. -/
theorem terminal_same (w : Orbit T) (n : ℕ) (hq : z.q i = w.q i)
    (h : ∀ j ∈ Ioc i (i+n+1), z.ball j = w.ball j) :
    terminal z i n = terminal w i n := by
  funext v
  rw [terminal,terminal,hq,route_same _ _ w (n+1) (by rw [Nat.cast_succ,← add_assoc]; exact h)]

/-- Terminal diff. -/
theorem terminal_diff (n : ℕ) :
    HasFDerivAt (terminal z i n)
      ((ContinuousLinearMap.fst ℝ E3 E3).comp
        ((fderiv ℝ (route z i (n+1)) (z.col i)).comp
          (ContinuousLinearMap.inr ℝ E3 E3))) (z.v i) :=
  by
    have h := (route_diff z i (n+1)).hasFDerivAt.comp (z.v i)
      (f := fun v => (z.q i,v)) (hasFDerivAt_prodMk_right (z.q i) (z.v i))
    exact h.fst

/-- Terminal deriv. -/
theorem terminal_deriv (n : ℕ) (v : E3) :
    fderiv ℝ (terminal z i n) (z.v i) v =
      (fderiv ℝ (route z i (n+1)) (z.col i) (0,v)).1 := by
  rw [(terminal_diff _ _ _).fderiv]
  rfl

/-- Terminal across. -/
theorem terminal_across (n : ℕ) :
    across (z.v i) (z.normal (i+n+1)) (fderiv ℝ (terminal z i n) (z.v i)) := by
  intro x _
  rw [terminal_deriv]
  exact route_tangent _ _ _ _

/-- Terminal beam. -/
theorem terminal_beam (n : ℕ) (v : E3) (hv : ⟪z.v i,v⟫ = 0) :
    transverse (z.v (i+n+1)) (fderiv ℝ (terminal z i n) (z.v i) v) =
      beam z i (n+1) v := by
  have h := congrArg Prod.fst (route_motion z i (n+1) (0,v) hv).2
  rw [terminal_deriv,beam_apply]
  simpa only [Nat.cast_succ,← add_assoc,show transverse (z.v i) 0 = 0 by
    rw [transverse,inner_zero_right,zero_smul,sub_zero]] using h

/-- Flux density, area change from velocity to terminal position.
Both measures use ordinary area on their respective spheres. -/
theorem terminal_area (n : ℕ) :
    area (z.v i) (z.normal (i+n+1)) (fderiv ℝ (terminal z i n) (z.v i)) =
      jac z i n / z.cosine (i+n+1) := by
  let X := fderiv ℝ (terminal z i n) (z.v i)
  let p := i+n+1
  have h : expand (z.v i) (z.v p) (plane (z.v p) * X) =
      expand (z.v i) (z.v p) (beam z i (n+1)) := by
    ext1 v
    rw [expand_apply,expand_apply,mul_apply_eq_comp,plane_apply,
      terminal_beam z i n _ (plane_range (z.v_unit _) v)]
  have hj : area (z.v i) (z.v p) (plane (z.v p) * X) = jac z i n := by
    rw [area,h]
    rfl
  rw [area_mul (z.normal_unit _) (z.v_unit _) (terminal_across z i n),
    area_projection _ (z.v_unit _),real_inner_comm (z.v p) (z.normal p),
    ← Orbit.cosine,abs_of_pos (z.cosine_pos p)] at hj
  exact (eq_div_iff (z.cosine_pos p).ne').mpr ((mul_comm _ _).trans hj)

end Flows.Billiards3D.Section.Curvature
