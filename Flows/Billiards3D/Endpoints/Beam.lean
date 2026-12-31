import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Flows.Billiards3D.Endpoints.Motion

/-! # Determinants on the planes orthogonal to the velocities.
The convention for extending a plane map to the ambient space is that
of Billiard3D.Steps.JacobianCore -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

section
variable {x y z : E3} {X Y : Op} {s : ℝ}

/-- Extension of a map between two transverse planes.
The source normal x is sent to the target normal y. -/
def plane (x : E3) : Op := 1 - rank x
/-- Expand. -/
def expand (x y : E3) (X : Op) : Op := X * plane x + (innerSL ℝ x).smulRight y
/-- Across. -/
def across (x y : E3) (X : Op) : Prop := ∀ v, ⟪x,v⟫ = 0 → ⟪y,X v⟫ = 0
/-- Area. -/
def area (x y : E3) (X : Op) := |LinearMap.det (expand x y X).toLinearMap|

/-- Plane apply. -/
theorem plane_apply (x v : E3) : plane x v = transverse x v := rfl

/-- Expand apply. -/
theorem expand_apply (x y : E3) (X : Op) (v : E3) :
    expand x y X v = X (transverse x v) + ⟪x,v⟫ • y := rfl

/-- Plane range. -/
theorem plane_range (hx : ‖x‖ = 1) (v : E3) : ⟪x,transverse x v⟫ = 0 := by
  rw [transverse,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
  ring

/-- Mul. -/
theorem across.mul (hf : across y z Y) (hg : across x y X) : across x z (Y*X) :=
  fun v hv => hf _ (hg v hv)

/-- Expand eq. -/
theorem expand_eq (h : X x = y) : expand x y X = X := by
  ext1 v
  rw [expand_apply,transverse,map_sub,map_smul,h,sub_add_cancel]

/-- Expand mul. -/
theorem expand_mul (hy : ‖y‖ = 1) (hx : ‖x‖ = 1) (h : across x y X) (z : E3) (Y : Op) :
    expand x z (Y*X) = expand y z Y * expand x y X := by
  ext1 v
  rw [expand_apply,mul_apply_eq_comp,mul_apply_eq_comp,expand_apply,expand_apply,
    transverse.add,transverse.smul,transverse.self hy,smul_zero,add_zero,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hy,h _ (plane_range hx v)]
  have ht : transverse y (X (transverse x v)) = X (transverse x v) := by
    rw [transverse,h _ (plane_range hx v),zero_smul,sub_zero]
  rw [ht]
  simp

/-- Multiplicativity on the transverse planes. -/
theorem area_mul (hy : ‖y‖ = 1) (hx : ‖x‖ = 1) (h : across x y X) (z : E3) (Y : Op) :
    area x z (Y*X) = area y z Y * area x y X := by
  unfold area
  rw [expand_mul hy hx h]
  change |LinearMap.det ((expand y z Y).toLinearMap * (expand x y X).toLinearMap)| = _
  rw [map_mul,abs_mul]

/-- Area isometry. -/
theorem area_isometry (h : X x = y) (hu : ∀ v, ‖X v‖ = ‖v‖) : area x y X = 1 := by
  rw [area,expand_eq h,← LinearMap.normDet_eq_abs_det]
  exact LinearIsometry.normDet_eq_one (⟨X.toLinearMap,hu⟩ : E3 →ₗᵢ[ℝ] E3)

/-- Plane area scales quadratically. -/
theorem area_scalar (hx : ‖x‖ = 1) (hs : 0 < s) :
    area x x (s • (1:Op)) = s^2 := by
  let f := (s⁻¹-1) • (innerSL ℝ x : E3 →ₗ[ℝ] ℝ)
  have he : (expand x x (s • (1:Op))).toLinearMap = s • LinearMap.transvection f x := by
    ext1 v
    change expand _ _ _ _ = _
    rw [expand_apply,LinearMap.smul_apply,LinearMap.transvection.apply,smul_apply,
      one_apply_eq_self,transverse]
    simp only [f,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,smul_eq_mul]
    rw [smul_add,smul_smul,← mul_assoc,mul_sub,mul_inv_cancel₀ hs.ne']
    module
  rw [area,he,LinearMap.det_smul,LinearMap.transvection.det,finrank_euclideanSpace_fin]
  simp only [f,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
    smul_eq_mul,real_inner_self_eq_norm_sq,hx,one_pow,mul_one]
  norm_num
  rw [abs_of_pos hs]
  field_simp

/- Projection of the tangent plane of a sphere. -/

/-- Shear. -/
theorem shear (x y v : E3) :
    LinearMap.transvection (innerSL ℝ x : E3 →ₗ[ℝ] ℝ) y v = v + ⟪x,v⟫ • y := rfl

/-- Projection to another plane costs the absolute cosine. -/
theorem area_projection (x : E3) (hy : ‖y‖ = 1) :
    area x y (plane y) = |⟪x,y⟫| := by
  let h := LinearMap.transvection (innerSL ℝ y : E3 →ₗ[ℝ] ℝ) (-transverse y x)
  let g := LinearMap.transvection (innerSL ℝ (x-y) : E3 →ₗ[ℝ] ℝ) y
  have he : (expand x y (plane y)).toLinearMap = h*g := by
    ext1 v
    change expand x y (plane y) v = h (g v)
    dsimp only [h,g]
    rw [expand_apply,plane_apply,shear,shear,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hy,inner_sub_left,transverse,
      transverse,inner_sub_right,real_inner_smul_right]
    simp only [transverse]
    module
  unfold h g at he
  rw [area,he,map_mul,LinearMap.transvection.det,LinearMap.transvection.det]
  simp only [ContinuousLinearMap.coe_coe,innerSL_apply_apply,inner_neg_right,plane_range hy,
    inner_sub_left,real_inner_self_eq_norm_sq,hy]
  congr 1
  ring

end

/-! Motion with zero position at a prescribed later collision. -/
variable {T : Table} (z : Orbit T) (i : ℤ)

/-- Normal rev. -/
theorem normal_rev : z.rev.normal (-i) = z.normal i := by
  rw [Orbit.normal,z.radial_rev,Orbit.radius,z.ball_rev,neg_neg]
  rfl

/-- Rho rev. -/
theorem rho_rev : rho z.rev (-i) = rho z i := by rw [rho,normal_rev,rho]

/-- Eta rev. -/
theorem eta_rev : eta z.rev (-(i+1)) = -(rho z (i+1) (eta z (i+1))) := by
  rw [eta,eta,transverse,transverse,normal_rev,z.v_rev,neg_neg,add_sub_cancel_right,
    inner_neg_left,z.incoming_cosine,neg_neg,map_sub,map_smul,rho_out]
  rw [show ⟪z.v (i+1),z.normal (i+1)⟫ = z.cosine (i+1) from rfl,rho,reflect_apply,
    real_inner_self_eq_norm_sq,z.normal_unit]
  module

/-- The reverse jump is the reflected forward jump. -/
theorem J_rev (x : E3) :
    rho z (i+1) (J z.rev (-(i+1)) x) = J z (i+1) (rho z (i+1) x) := by
  have hr : z.rev.radius (-(i+1)) = z.radius (i+1) := by
    rw [Orbit.radius,z.ball_rev,neg_neg,Orbit.radius]
  simp only [J,hr,Orbit.cosine_rev,neg_neg,eta_rev,add_apply,smul_apply,rank_apply,
    one_apply_eq_self,map_add,map_smul,inner_neg_left,rho,reflect_twice (z.normal_unit _),
    reflect_symm,neg_smul,smul_neg]

/-- Reverse update. -/
theorem reverse_update (n : ℕ) (x : E3) :
    rho z (i+1) (out z.rev (-(i+1)) n x) =
      K z.rev (-(i+1)) n (rho z (i+1) x) + J z (i+1) (rho z (i+1) x) := by
  rw [out,theta,add_apply,map_add,mul_apply_eq_comp,mul_apply_eq_comp,rho_rev,J_rev]
  rw [rho,reflect_twice (z.normal_unit _)]

/-- Back k. -/
theorem back_K (n : ℕ) :
    K z.rev (-i) (n+1) = advance (z.length i) (out z.rev (-(i+1)) n) := by
  rw [K,z.length_rev,show -(-i-1)-1 = i by omega,show -i-1 = -(i+1) by omega]
  rfl

/-- A future source propagated through one forward step. -/
theorem future_step (n : ℕ) (x : E3) :
    let h := motion z i 1 x (future z i (n+1) x)
    h.2 = future z (i+1) n h.1 := by
  intro h
  let Y := out z.rev (-(i+1)) n
  let a := V (z.length i) Y x
  have h₀ : a + z.length i • Y a = x :=
    (out_form z.rev (-(i+1)) n).resolve (z.length_pos i).le x
  have h₁ : x+z.length i • future z i (n+1) x = a := by
    rw [future,back_K,neg_apply,advance,mul_apply_eq_comp,smul_neg,← sub_eq_add_neg]
    exact sub_eq_iff_eq_add.mpr h₀.symm
  have h₂ : future z i (n+1) x = -Y a := by rw [future,back_K]; rfl
  dsimp only [h]
  rw [motion_succ,motion,Nat.cast_zero,add_zero]
  dsimp only
  rw [h₁,h₂,map_neg]
  change -(rho z (i+1) (out z.rev (-(i+1)) n a)) + _ = _
  rw [reverse_update,future,neg_apply]
  abel

/-- Future one. -/
theorem future_one (x : E3) : (motion z i 1 x (future z i 0 x)).1 = 0 := by
  have hh : z.rev.length (-i-1) = z.length i := by
    rw [z.length_rev,show -(-i-1)-1 = i by omega]
  rw [motion_succ,motion,Nat.cast_zero,add_zero]
  dsimp only
  rw [future,K,hh,neg_apply,smul_apply,one_apply_eq_self,smul_neg,
    smul_inv_smul₀ (z.length_pos i).ne',add_neg_cancel,map_zero]

/-- A future source focuses at its own collision. -/
theorem focuses (n : ℕ) (x : E3) :
    (motion z i (n+1) x (future z i n x)).1 = 0 := by
  induction n generalizing i x with
  | zero => exact future_one z i x
  | succ n ih =>
    rw [show n+1+1 = 1+(n+1) by omega,motion_add,Nat.cast_one,future_step,ih]

/-- Operator factorization at an intermediate collision.
There are m+1 flights before the intermediate collision and n+1 after it. -/
theorem beam_split (m n : ℕ) :
    let p := i+m+1
    beam z i (m+1+(n+1)) =
      beam z p (n+1) * (out z p m - future z p n) * beam z i (m+1) := by
  intro p
  apply ContinuousLinearMap.ext
  intro y
  let x := beam z i (m+1) y
  have h := congrArg Prod.fst (motion_sub z p (n+1) x (out z p m x) x (future z p n x))
  rw [sub_self,Prod.fst_sub,focuses,sub_zero] at h
  rw [beam_apply,motion_add,beam_graph,Nat.cast_add,Nat.cast_one,← add_assoc,
    mul_apply_eq_comp,mul_apply_eq_comp,sub_apply]
  exact h.symm

/- The source maps send transverse vectors to transverse vectors. -/

/-- Across rho. -/
theorem across_rho : across (z.v i) (z.v (i+1)) (rho z (i+1)) := by
  intro v hv
  rw [rho,← reflect_symm,← show rho z (i+1) = reflect (z.normal (i+1)) from rfl,rho_out,hv]

/-- Across flight. -/
theorem across_flight (n : ℕ) :
    across (z.v i) (z.v i) (1+z.length i • out z i n) := by
  intro v hv
  rw [add_apply,one_apply_eq_self,smul_apply,inner_add_right,hv,real_inner_smul_right,
    (out_axis z i n).perp (out_form z i n) hv,mul_zero,add_zero]

/-- Across future. -/
theorem across_future (n : ℕ) : across (z.v i) (z.v i) (future z i n) := by
  intro v hv
  have h := K_axis z.rev (-i-1) n
  rw [sub_add_cancel,z.v_rev,show -(-i-1)-1 = i by omega] at h
  have he := h.perp (K_form _ _ _) (x := v) (by rw [inner_neg_left,hv,neg_zero])
  rw [future,neg_apply,inner_neg_right,← inner_neg_left]
  exact he

/-- Across gap. -/
theorem across_gap (m n : ℕ) :
    across (z.v i) (z.v i) (out z i m - future z i n) := by
  intro v hv
  rw [sub_apply,inner_sub_right,(out_axis z i m).perp (out_form z i m) hv,
    across_future z i n v hv,sub_zero]

/-- Across beam. -/
theorem across_beam (n : ℕ) :
    across (z.v i) (z.v (i+n+1)) (beam z i (n+1)) := by
  induction n with
  | zero =>
    intro v hv
    rw [beam_one,Nat.cast_zero,add_zero]
    apply across_rho z i
    rw [real_inner_smul_right,hv,mul_zero]
  | succ n ih =>
    intro v hv
    rw [beam_step,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact across_rho _ _ _ (across_flight _ _ _ _ (ih v hv))

/- Factorization of the position determinant. -/

/-- Absolute area of a point source after n+1 flights.
The initial collision is i. The intermediate collision indexed by j
is at i+j+1. -/
def jac (n : ℕ) := area (z.v i) (z.v (i+n+1)) (beam z i (n+1))
/-- Stretch. -/
def stretch (n : ℕ) := area (z.v i) (z.v i) (1 + z.length i • out z i n)
/-- Separation area. -/
def separationArea (m n : ℕ) := area (z.v i) (z.v i) (out z i m - future z i n)

/-- Area rho. -/
theorem area_rho : area (z.v i) (z.v (i+1)) (rho z (i+1)) = 1 :=
  area_isometry (rho_in z i) (reflect_isometry (z.normal_unit _))

/-- Jac zero. -/
theorem jac_zero : jac z i 0 = z.length i ^ 2 := by
  have he : beam z i 1 = rho z (i+1) * (z.length i • (1:Op)) := by
    ext1 v
    exact beam_one z i v
  have h : across (z.v i) (z.v i) (z.length i • (1:Op)) := by
    intro v hv
    rw [smul_apply,one_apply_eq_self,real_inner_smul_right,hv,mul_zero]
  rw [jac,he,Nat.cast_zero,add_zero,area_mul (z.v_unit i) (z.v_unit i) h,
    area_rho,one_mul,area_scalar (z.v_unit i) (z.length_pos i)]

/-- Jac succ. -/
theorem jac_succ (n : ℕ) : jac z i (n+1) = jac z i n * stretch z (i+n+1) n := by
  let p := i+n+1
  have he : beam z i (n+1+1) = rho z (p+1) *
      (1+z.length p • out z p n) * beam z i (n+1) := by
    ext1 v
    exact beam_step z i n v
  rw [jac,he,Nat.cast_add,Nat.cast_one,← add_assoc,
    area_mul (z.v_unit (i+n+1)) (z.v_unit _) (across_beam z i n),
    area_mul (z.v_unit p) (z.v_unit p) (across_flight z p n)]
  change area (z.v p) (z.v (p+1)) (rho z (p+1)) * stretch z p n * jac z i n = _
  rw [area_rho,one_mul,mul_comm]

/-- Flux density, determinant product. -/
theorem jac_prod (n : ℕ) :
    jac z i n = z.length i^2 * ∏ j ∈ Finset.range n, stretch z (i+j+1) j := by
  induction n with
  | zero => simp [jac_zero]
  | succ n ih => rw [jac_succ,ih,Finset.prod_range_succ,mul_assoc]

/-- Jacobian factorization. The two positive numbers of flights
are m+1 and n+1. -/
theorem jac_split (m n : ℕ) :
    let p := i+m+1
    jac z i (m+1+n) = jac z i m * jac z p n * separationArea z p m n := by
  intro p
  have h := beam_split z i m n
  change beam z i (m+1+(n+1)) = beam z p (n+1) * (out z p m-future z p n) * beam z i (m+1) at h
  rw [jac,add_assoc (m+1) n 1,h]
  rw [show i+(↑(m+1+n):ℤ)+1 = p+n+1 by unfold p; omega,
    area_mul (z.v_unit p) (z.v_unit _) (across_beam z i m),
    area_mul (z.v_unit p) (z.v_unit p) (across_gap z p m n)]
  change jac z p n * separationArea z p m n * jac z i m = _
  ring

end Flows.Billiards3D.Section.Curvature
end
