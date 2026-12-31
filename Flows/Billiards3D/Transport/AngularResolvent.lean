import Flows.Billiards3D.Transport.AngularSplit

/-! # Reflection resolvents and curvature derivatives -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular

variable {n p z : E3} {X Y K : Mat} {s τ κ c D b : ℝ}

/-- Cancel three. -/
private theorem cancel_three {R : Type*} [Monoid R] {A B U V F : R}
    (hA : A*U = 1) (hB : B*V = 1) (hF : F*F = 1) :
    A * F * B * (V * F * U) = 1 := by
  rw [← mul_assoc,← mul_assoc,mul_assoc _ B,hB,mul_one,mul_assoc A,hF,mul_one,hA]

/-- Position inverse. -/
theorem position_inverse (hn : ‖n‖ = 1) (ht : IsUnit (1 + τ • K))
    (hs : IsUnit (1 + s • outgoing κ n p τ K)) :
    position κ n p τ s K * inversePosition κ n p τ s K = 1 ∧
    inversePosition κ n p τ s K * position κ n p τ s K = 1 := by
  have e : reflOp n * reflOp n = 1 := by
    apply LinearMap.ext
    intro v
    exact reflOp_reflOp hn v
  exact ⟨cancel_three (Ring.mul_inverse_cancel _ hs) (Ring.mul_inverse_cancel _ ht) e,
    cancel_three (Ring.inverse_mul_cancel _ ht) (Ring.inverse_mul_cancel _ hs) e⟩

/-- Regular positive. -/
theorem regular_positive (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hc : 0 ≤ -⟪p,n⟫)
    (hk : 0 ≤ κ) (hx : ∀ v, 0 ≤ ⟪v,X v⟫) (v : E3) :
    0 ≤ ⟪v,thetaZero κ n p X v⟫ := by
  rw [real_inner_comm,inner_thetaZero,real_inner_self_eq_norm_sq,
    real_inner_comm (reflOp n v)]
  have e := abs_real_inner_le_norm (reflOp n p) v
  rw [norm_reflOp hn,hp,one_mul] at e
  refine add_nonneg (hx _) (mul_nonneg (by positivity) (sub_nonneg.mpr ?_))
  rw [← sq,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) e _

/-- Denom. -/
def denom (c κ s : ℝ) (Y : Mat) (z : E3) := c + 2*s*κ*⟪z,res s Y z⟫

/-- Denom lower. -/
theorem denom_lower (hs : 0 ≤ s) (hk : 0 ≤ κ) (hc : c ∈ Icc (0:ℝ) 1)
    (hz : ‖z‖^2 = 1-c^2) (hY : ∀ v, 0 ≤ ⟪v,Y v⟫)
    (hb : 0 ≤ b) (hy : ∀ v, ‖Y v‖ ≤ b*‖v‖) :
    min 1 (2*s*κ/(1+s*b)^2) ≤ denom c κ s Y z := by
  let v := res s Y z
  have he : v + s • Y v = z := resolvent_eq (isUnit_one_add_smul hs hY) _
  have h1 : ‖v‖^2 ≤ ⟪z,v⟫ := by
    rw [← he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm v]
    exact le_add_of_nonneg_right (mul_nonneg hs (hY _))
  have h2 : ‖z‖ ≤ (1+s*b)*‖v‖ := by
    rw [← he,add_mul,one_mul,mul_assoc]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    gcongr
    exact hy _
  have h3 : ‖z‖^2 ≤ (1+s*b)^2 * ⟪z,v⟫ := by
    have h := pow_le_pow_left₀ (norm_nonneg z) h2 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  have h4 : 2*s*κ/(1+s*b)^2 * ‖z‖^2 ≤ 2*s*κ*⟪z,v⟫ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc _ ⟪z,v⟫,mul_comm ⟪z,v⟫]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  let d := min 1 (2*s*κ/(1+s*b)^2)
  have h5 : d * c^2 ≤ c := (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans
    (by nlinarith [hc.1,hc.2])
  have h6 : d * ‖z‖^2 ≤ 2*s*κ*⟪z,v⟫ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h4
  change d ≤ c + 2*s*κ*⟪z,v⟫
  rw [hz] at h6
  linarith

/-- Rank one. -/
theorem rank_one (hc : c ≠ 0)
    (hY : IsUnit (1 + s • Y))
    (hX : IsUnit (1 + s • X)) (he : X = Y + (2*κ/c) • dyadOp z)
    (hd : denom c κ s Y z ≠ 0) (u : E3) :
    res s X u = res s Y u - (2*s*κ*⟪z,res s Y u⟫ / denom c κ s Y z) • res s Y z := by
  let w := res s X u
  let m := res s Y
  let a := s*(2*κ/c)*⟪z,w⟫
  have e : w + s • X w = u := resolvent_eq hX _
  have e' : u = (1 + s • Y) w + a • z := by
    rw [← e,he,LinearMap.add_apply,LinearMap.smul_apply,dyadOp_apply,smul_add]
    change w + (_ + _) = w + s • Y w + a • z
    rw [← add_assoc,smul_smul,smul_smul]
  have h : m u = w + a • m z := by
    have h1 : m * (1 + s • Y) = 1 := Ring.inverse_mul_cancel _ hY
    have h2 : m ((1 + s • Y) w) = w := by
      change (m * (1 + s • Y)) w = w
      rw [h1]; rfl
    rw [e',map_add,map_smul,h2]
  have ha : 2*s*κ*⟪z,m u⟫ / denom c κ s Y z = a := by
    rw [div_eq_iff hd,h,inner_add_right,real_inner_smul_right]
    change _ = a * (c + 2*s*κ*⟪z,m z⟫)
    unfold a
    field_simp
  change w = m u - (2*s*κ*⟪z,m u⟫ / denom c κ s Y z) • m z
  rw [ha,h,add_sub_cancel_right]

/-- Reflection formula. -/
theorem reflection_formula (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hc : ⟪p,n⟫ < 0)
    (hk : 0 < κ) (hs : 0 < s) (hx : ∀ v, 0 ≤ ⟪v,X v⟫)
    (hb : 0 ≤ b) (hy : ∀ v, ‖X v‖ ≤ b*‖v‖) :
    let Y := thetaZero κ n p X
    let z := etaOut n p
    let d := denom (-⟪p,n⟫) κ s Y z
    min 1 (2*s*κ/(1+s*(b+4*κ))^2) ≤ d ∧
    ∀ u, res s (thetaOp κ n p X) u =
      res s Y u - (2*s*κ*⟪z,res s Y u⟫ / d) • res s Y z := by
  have hz := norm_etaOut_sq hn hp
  have hu : -⟪p,n⟫ ∈ Icc (0:ℝ) 1 := ⟨by linarith,by nlinarith [sq_nonneg ‖etaOut n p‖]⟩
  have hY := regular_positive hn hp hu.1 hk.le hx
  have hd := denom_lower hs.le hk.le hu hz hY (by positivity) (norm_thetaZero_le hn hp hk.le hy)
  refine ⟨hd,rank_one (neg_ne_zero.mpr hc.ne) (isUnit_one_add_smul hs.le hY)
    (isUnit_one_add_smul hs.le ?_) rfl
    (lt_of_lt_of_le (by positivity) hd).ne'⟩
  rw [thetaOp_eq_Kop hn hp hc.ne]
  exact Kop_nonneg hn hc hk.le hx

section Operators

open RealInnerProductSpace ContinuousLinearMap
variable {Op : Type*} [NormedRing Op] [NormedAlgebra ℝ Op] [HasSummableGeomSeries Op]

/-- FreeK. -/
def freeK (s : ℝ) (K : Op) := Ring.inverse (1 + s • K) * K

variable {s τ κ : ℝ} {K : Op} {n p : E3}

/-- Inv diff. -/
theorem inv_diff (A : Op) (h : IsUnit A) : HasFDerivAt Ring.inverse
    (-mulLeftRight ℝ Op (Ring.inverse A) (Ring.inverse A)) A := by
  obtain ⟨u,rfl⟩ := h
  rw [Ring.inverse_unit]
  exact hasFDerivAt_ringInverse u

/-- Product rule. -/
private theorem product_rule {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (U H B : R) (h : U * (1 + s • B) = 1) :
    U * H + -(U * (s • H) * U) * B = U * H * U := by
  rw [mul_add,mul_one,mul_smul_comm] at h
  have e : 1 - s • (U * B) = U := sub_eq_of_eq_add h.symm
  rw [neg_mul,← sub_eq_add_neg,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_assoc (U*H),← mul_smul_comm]
  conv_lhs => lhs; rw [← mul_one (U*H)]
  rw [← mul_sub,e]

/-- Free diff. -/
theorem free_diff (h : IsUnit (1 + s • K)) :
    HasFDerivAt (freeK s)
      (mulLeftRight ℝ Op (Ring.inverse (1 + s • K)) (Ring.inverse (1 + s • K))) K := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) K
  have hf := ((inv_diff _ h).comp K ((hi.const_smul s).const_add 1)).mul' hi
  refine hf.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro H
  exact product_rule _ _ _ (Ring.inverse_mul_cancel _ h)

/-- Update. -/
def update (R Z : Op) (τ s : ℝ) (K : Op) :=
  freeK s (R * freeK τ K * R + Z)

/-- Update diff. -/
theorem update_diff {R Z : Op} (ht : IsUnit (1 + τ • K))
    (hs : IsUnit (1 + s • (R * freeK τ K * R + Z))) :
    let U := Ring.inverse (1 + τ • K)
    let V := Ring.inverse (1 + s • (R * freeK τ K * R + Z))
    HasFDerivAt (update R Z τ s) (mulLeftRight ℝ Op (V * R * U) (U * R * V)) K := by
  let U := Ring.inverse (1 + τ • K)
  let V := Ring.inverse (1 + s • (R * freeK τ K * R + Z))
  have hf := (free_diff hs).comp K ((((free_diff ht).const_mul R).mul_const' R).add_const Z)
  refine hf.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro H
  change V * (R * (U * H * U) * R) * V = V * R * U * H * (U * R * V)
  simp only [mul_assoc]

/-- Norm update. -/
theorem norm_update {R Z : Op} (ht : IsUnit (1 + τ • K))
    (hs : IsUnit (1 + s • (R * freeK τ K * R + Z)))
    (hu : ‖Ring.inverse (1 + τ • K)‖ ≤ 1) (hr : ‖R‖ ≤ 1)
    (hv : ‖Ring.inverse (1 + s • (R * freeK τ K * R + Z))‖ ≤ 1) :
    let U := Ring.inverse (1 + τ • K)
    let V := Ring.inverse (1 + s • (R * freeK τ K * R + Z))
    ∃ d : Op →L[ℝ] Op, HasFDerivAt (update R Z τ s) d K ∧ ‖d‖ ≤ 1 ∧
      ∀ H, d H = V * R * U * H * (U * R * V) := by
  have bound {A B : Op} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)
  refine ⟨_,update_diff ht hs,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,
    fun H => mulLeftRight_apply ..⟩
  intro H
  rw [mulLeftRight_apply]
  apply (norm_mul_le _ _).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (bound (bound hu hr) hv)).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bound (bound hv hr) hu)
      (norm_nonneg _)))

/-- End3. -/
abbrev End3 := E3 →L[ℝ] E3

/-- LiftMat. -/
def liftMat : Mat ≃+* End3 :=
  ⟨LinearMap.toContinuousLinearMap.toEquiv,fun _ _ => rfl,fun _ _ => rfl⟩

/-- Lift res. -/
theorem lift_res (s : ℝ) (Y : Mat) :
    liftMat (res s Y) = Ring.inverse (1 + s • liftMat Y) := by
  rw [res,map_ringInverse,map_add,map_one]
  rfl

/-- Lift free. -/
theorem lift_free (s : ℝ) (Y : Mat) : liftMat (Uop s Y) = freeK s (liftMat Y) := by
  change liftMat (res s Y * Y) = _
  rw [map_mul,lift_res]
  rfl

/-- Lift res bound. -/
theorem lift_res_bound {Y : Mat} (hs : 0 ≤ s) (hY : ∀ v, 0 ≤ ⟪v,Y v⟫) :
    IsUnit (1 + s • liftMat Y) ∧ ‖Ring.inverse (1 + s • liftMat Y)‖ ≤ 1 := by
  have h := (isUnit_one_add_smul hs hY).map liftMat
  rw [map_add,map_one] at h
  rw [← lift_res]
  refine ⟨h,ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_⟩
  rw [one_mul]
  exact (resolvent_le hs hY v).1

/-- Fixed. -/
def fixed (κ : ℝ) (n p : E3) := liftMat (thetaOp κ n p 0)

/-- Lift outgoing. -/
theorem lift_outgoing (κ : ℝ) (n p : E3) (τ : ℝ) (Y : Mat) :
    liftMat (outgoing κ n p τ Y) =
      liftMat (reflOp n) * freeK τ (liftMat Y) * liftMat (reflOp n) + fixed κ n p := by
  rw [fixed,← lift_free,← map_mul,← map_mul,← map_add]
  apply congrArg liftMat
  simp only [outgoing,thetaOp,thetaZero,LinearMap.zero_comp,LinearMap.comp_zero,
    zero_add,add_assoc]
  rfl

/-- Update eq. -/
theorem update_eq (κ : ℝ) (n p : E3) (τ s : ℝ) (Y : Mat) :
    update (liftMat (reflOp n)) (fixed κ n p) τ s (liftMat Y) =
      liftMat (Uop s (outgoing κ n p τ Y)) := by
  rw [lift_free,lift_outgoing]
  rfl

/-- Reflection diff. -/
theorem reflection_diff {Y : Mat} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hc : ⟪p,n⟫ < 0)
    (hk : 0 ≤ κ) (ht : 0 ≤ τ) (hs : 0 ≤ s) (hy : ∀ v, 0 ≤ ⟪v,Y v⟫) :
    ∃ d : End3 →L[ℝ] End3,
      HasFDerivAt (update (liftMat (reflOp n)) (fixed κ n p) τ s) d (liftMat Y) ∧
      ‖d‖ ≤ 1 ∧ ∀ H : Mat, d (liftMat H) =
        liftMat (normalMap κ n p τ s Y * H * inversePosition κ n p τ s Y) := by
  have ho : ∀ v, 0 ≤ ⟪v,outgoing κ n p τ Y v⟫ := by
    rw [outgoing,thetaOp_eq_Kop hn hp hc.ne]
    exact Kop_nonneg hn hc hk (Uop_nonneg ht (isUnit_one_add_smul ht hy) hy)
  obtain ⟨ht',hu⟩ := lift_res_bound ht hy
  have hr : ‖liftMat (reflOp n)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact (norm_reflOp hn v).le
  obtain ⟨hs',hv⟩ := lift_res_bound hs ho
  rw [lift_outgoing] at hs' hv
  obtain ⟨d,hd,hb,he⟩ := norm_update ht' hs' hu hr hv
  refine ⟨d,hd,hb,fun H => ?_⟩
  have eq : normalMap κ n p τ s Y =
      res s (outgoing κ n p τ Y) * reflOp n * res τ Y := rfl
  rw [he,eq,inversePosition]
  simp only [map_mul,lift_res,lift_outgoing]

end Operators

end Flows.Billiards3D.Front.Angular
