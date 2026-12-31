import Flows.Billiards3D.Geometry.Compare

/-! # Comparison with the reflection linearized at a third state -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ}
    {R H E : ℝ}

/-- The chord is nearly tangent at a third point.
The normal at each endpoint of the chord differs by at most E
from the prescribed unit normal. -/
theorem chord_mid {x y n : E3} {r : ℝ} (he : ‖x‖ = ‖y‖)
    (hx : ‖r • x - n‖ ≤ E) (hy : ‖r • y - n‖ ≤ E) :
    |⟪n,y-x⟫| ≤ E * ‖y-x‖ := by
  have hp := weighted_difference he r (-r)
  rw [add_neg_cancel,zero_div,zero_mul,neg_smul,sub_neg_eq_add,← neg_sub y,
    inner_neg_right,neg_eq_zero] at hp
  have hm : ⟪r • x - n,y-x⟫ + ⟪r • y - n,y-x⟫ = -(2*⟪n,y-x⟫) := by
    rw [inner_sub_left,inner_sub_left]
    rw [inner_add_left] at hp
    linarith
  have h := abs_add_le ⟪r • x - n,y-x⟫ ⟪r • y - n,y-x⟫
  rw [hm,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have bound {v : E3} (hv : ‖v‖ ≤ E) : |⟪v,y-x⟫| ≤ E * ‖y-x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  linarith only [h,bound hx,bound hy]

/-- The reflection derivative in the incoming frame.
Only the position contribution appears here. -/
def linear (z : Orbit T) (i : ℤ) (x : E3) :=
  (2*z.cosine i/z.radius i) • x + (2/z.radius i*⟪z.v i,x⟫) • z.normal i

/-- Projected jump. -/
theorem projected_jump (z : Orbit T) (i : ℤ) (x : E3) :
    J z i (transverse (z.v i) x) =
      ((2*z.cosine i/z.radius i) • x - (2/z.radius i*⟪z.v i,x⟫) • z.normal i) +
        (2/(z.radius i*z.cosine i)*⟪z.normal i,x⟫) • eta z i := by
  have hh : ⟪eta z i,transverse (z.v i) x⟫ =
      ⟪z.normal i,x⟫ - z.cosine i * ⟪z.v i,x⟫ := by
    rw [transverse,inner_sub_right,real_inner_smul_right,real_inner_comm (z.v i) (eta z i),
      eta_orthogonal,mul_zero,sub_zero,eta,transverse,inner_sub_left,real_inner_smul_left]
    rfl
  unfold J
  rw [add_apply,smul_apply,smul_apply,rank_apply,hh]
  change (2*z.cosine i/z.radius i) • transverse (z.v i) x + _ = _
  rw [← show z.normal i - z.cosine i • z.v i = eta z i from rfl]
  rw [transverse,smul_sub,smul_smul,smul_smul,mul_sub (2/(z.radius i*z.cosine i)),
    ← mul_assoc (2/(z.radius i*z.cosine i)),show 2/(z.radius i*z.cosine i)*z.cosine i =
      2/z.radius i from by have := z.radius_pos i; have := z.cosine_pos i; field_simp]
  have hc := z.cosine_pos i
  have hr := z.radius_pos i
  module

/-- The cost of replacing a chord by its tangent lift. -/
theorem jump_tangent (z : Orbit T) (i : ℤ) (x : E3)
    (hr : (z.radius i)⁻¹ ≤ R) (hc : (z.cosine i)⁻¹ ≤ H) :
    ‖rho z i (J z i (transverse (z.v i) x)) - linear z i x‖ ≤
      6*R*H*|⟪z.normal i,x⟫| := by
  have he : rho z i (J z i (transverse (z.v i) x)) - linear z i x =
      rho z i ((2/(z.radius i*z.cosine i)*⟪z.normal i,x⟫) • eta z i) -
        (4*z.cosine i/z.radius i * ⟪z.normal i,x⟫) • z.normal i := by
    rw [projected_jump,map_add,map_sub,map_smul,map_smul,rho,reflect_apply,reflect_apply,
      real_inner_self_eq_norm_sq,z.normal_unit,linear]
    module
  rw [he]
  have hn := z.cosine_pos i
  have hv := z.radius_pos i
  have hR := (inv_pos.mpr hv).trans_le hr
  have hH := (one_le_inv₀ hn).mpr (z.cosine_le_one i) |>.trans hc
  refine (norm_sub_le _ _).trans ?_
  rw [rho,reflect_isometry (z.normal_unit i),norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2/(z.radius i*z.cosine i)),
    abs_of_pos (by positivity : 0 < 4*z.cosine i/z.radius i),z.normal_unit,mul_one]
  have h1 : 2/(z.radius i*z.cosine i) ≤ 2*R*H := by
    rw [div_eq_mul_inv,mul_inv,← mul_assoc]
    gcongr
  have h2 : 4*z.cosine i/z.radius i ≤ 4*R*H := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul (mul_le_of_le_one_right (by norm_num) (z.cosine_le_one i)) hr
      (by positivity) (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hH)
  have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg ⟪z.normal i,x⟫)
  have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg ⟪z.normal i,x⟫)
  have h5 := mul_le_of_le_one_right (by positivity : 0 ≤ 2/(z.radius i*z.cosine i) *
    |⟪z.normal i,x⟫|) (eta_norm z i)
  linarith only [h3,h4,h5]

end Flows.Billiards3D.Section.Curvature
end

/- The reflected velocity difference. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ} {R H E : ℝ}

/-- Jump identity. -/
theorem jump_identity (hw : Agree z w A) (hu : Agree z u A) (hi : i+1 ∈ A) :
    rho z (i+1) (dv w u (i+1)) - dv w u i - linear z (i+1) (dq w u (i+1)) =
      (2*(u.cosine (i+1)-w.cosine (i+1))) • (u.normal (i+1)-z.normal (i+1)) +
      (2*(⟪w.normal (i+1)-z.normal (i+1),dv w u (i+1)⟫ +
        (z.radius (i+1))⁻¹*⟪dv z u (i+1),dq w u (i+1)⟫)) • z.normal (i+1) +
      (2*(w.cosine (i+1)-z.cosine (i+1))*(z.radius (i+1))⁻¹) • dq w u (i+1) := by
  have hn : u.normal (i+1)-w.normal (i+1) = (z.radius (i+1))⁻¹ • dq w u (i+1) := by
    rw [Orbit.normal,Orbit.normal,dq,hu.radius hi,hw.radius hi,smul_sub]
  have h₁ : dv w u (i+1) - dv w u i =
      (2*(u.cosine (i+1)-w.cosine (i+1))) • u.normal (i+1) +
      (2*w.cosine (i+1)) • ((z.radius (i+1))⁻¹ • dq w u (i+1)) := by
    rw [← hn,dv,dv,w.reflection,u.reflection]
    module
  have h₂ : u.cosine (i+1)-w.cosine (i+1) =
      ⟪w.normal (i+1),dv w u (i+1)⟫ +
      (z.radius (i+1))⁻¹*⟪u.v (i+1),dq w u (i+1)⟫ := by
    rw [← real_inner_smul_right,← hn,inner_sub_right,real_inner_comm (dv _ _ _),dv,
      inner_sub_left,Orbit.cosine,Orbit.cosine]
    ring
  rw [rho,reflect_apply,sub_right_comm (dv w u (i+1)),h₁,linear,inner_sub_left,
    show dv z u (i+1) = u.v (i+1)-z.v (i+1) from rfl,inner_sub_left,h₂]
  module

/-- Jump error. -/
theorem jump_error (hw : Agree z w A) (hu : Agree z u A) (hi : i+1 ∈ A)
    (hr : (z.radius (i+1))⁻¹ ≤ R) (hR : 1 ≤ R)
    (he : gap z w (i+1) ≤ E) (hf : gap z u (i+1) ≤ E) :
    ‖rho z (i+1) (dv w u (i+1)) - dv w u i - linear z (i+1) (dq w u (i+1))‖ ≤
      6*R^2*E*gap w u (i+1) := by
  have hp := zero_lt_one.trans_le hR
  have hE := (gap_nonneg _ _ _).trans he
  obtain ⟨h₁,h₂,_⟩ := data hw hi hr hR
  have h₃ := (data hu hi hr hR).1
  have h₄ := (data (hw.symm.trans hu) hi ((hw.radius hi).symm ▸ hr) hR).2.1
  have h₅ := (abs_real_inner_le_norm (w.normal (i+1)-z.normal (i+1)) (dv w u (i+1))).trans
    (mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left he hp.le)) (norm_nonneg _))
  have hv : ‖dv z u (i+1)‖ ≤ E := (le_add_of_nonneg_left (norm_nonneg _)).trans hf
  have h₆ := (abs_real_inner_le_norm (dv z u (i+1)) (dq w u (i+1))).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have ha : 0 < (z.radius (i+1))⁻¹ := inv_pos.mpr (z.radius_pos _)
  rw [jump_identity hw hu hi]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ)<2),
    z.normal_unit,mul_one]
  have a := mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2))
    (h₃.trans (mul_le_mul_of_nonneg_left hf hp.le)) (norm_nonneg _)
    (by have := gap_nonneg w u (i+1); positivity)
  have b := (abs_add_le _ ((z.radius (i+1))⁻¹ * ⟪dv z u (i+1),dq w u (i+1)⟫)).trans
    (add_le_add h₅ (by rw [abs_mul,abs_of_pos ha]))
  have c := mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left he hp.le))
      (by norm_num : (0:ℝ) ≤ 2)) hr ha.le (by positivity)) (norm_nonneg (dq w u (i+1)))
  have f := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le hR)
    (show 0 ≤ E*gap w u (i+1) by have := gap_nonneg w u (i+1); positivity)
  unfold gap at a f ⊢
  linarith only [a,b,c,f,mul_le_mul hr h₆ (abs_nonneg _) hp.le,show 0 ≤ R^2*E*‖dv w u (i+1)‖ by positivity]

end Flows.Billiards3D.Section.Curvature
end

/- Reflection of the deviation from a linearized source. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ} {R H E : ℝ}

/-- Projected chord. -/
theorem projected_chord (z : Orbit T) (i : ℤ) (x : E3) :
    ‖rho z (i+1) (transverse (z.v (i+1)) x) - transverse (z.v i) x‖ ≤
      2*|⟪z.normal (i+1),x⟫| := by
  have hs : ⟪z.v i,rho z (i+1) x⟫ = ⟪z.v (i+1),x⟫ := by
    rw [rho,← reflect_symm,← show rho z (i+1) = reflect (z.normal (i+1)) from rfl, rho_in]
  have hh : rho z (i+1) (transverse (z.v (i+1)) x) =
      transverse (z.v i) (rho z (i+1) x) := by
    rw [transverse,map_sub,map_smul,rho_out,transverse,hs]
  rw [hh,← transverse.sub]
  refine (transverse.norm_le _ (z.v_unit i)).trans ?_
  rw [rho,reflect_apply,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    z.normal_unit,mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

/-- Deviation at the end of a flight and after reflection.
The two velocities are compared in ambient coordinates. -/
def arriving (z w u : Orbit T) (i : ℤ) (X : Op) :=
  dv w u i - X (transverse (z.v i) (dq w u (i+1)))

/-- Departing. -/
def departing (z w u : Orbit T) (i : ℤ) (X : Op) :=
  dv w u i - X (transverse (z.v i) (dq w u i))

/-- Turn identity. -/
theorem turn_identity (z w u : Orbit T) (i : ℤ) (X : Op) :
    let j := i+1
    let a := dq w u j
    rho z j (departing z w u j (theta z j X)) - arriving z w u i X =
      (rho z j (dv w u j) - dv w u i - linear z j a) -
      (rho z j (J z j (transverse (z.v j) a)) - linear z j a) -
      X (rho z j (transverse (z.v j) a) - transverse (z.v i) a) := by
  intro j a
  rw [departing,arriving,theta,map_sub,add_apply,mul_apply_eq_comp,
    mul_apply_eq_comp,map_add,map_sub,rho,reflect_twice (z.normal_unit _)]
  dsimp [j,a,rho]
  abel

/-- A uniform error bound for a single reflection. -/
theorem turn_error (hw : Agree z w A) (hu : Agree z u A) (hi : i+1 ∈ A)
    (hr : (z.radius (i+1))⁻¹ ≤ R) (hR : 1 ≤ R)
    (he : gap z w (i+1) ≤ E) (hf : gap z u (i+1) ≤ E)
    (hc : (z.cosine (i+1))⁻¹ ≤ H) (X : Op) (hx : ‖X‖ ≤ R) :
    ‖rho z (i+1) (departing z w u (i+1) (theta z (i+1) X)) - arriving z w u i X‖ ≤
      14*R^2*H*E*gap w u (i+1) := by
  have hp := zero_lt_one.trans_le hR
  have hE := (gap_nonneg _ _ _).trans he
  have hH := ((one_le_inv₀ (z.cosine_pos _)).mpr (z.cosine_le_one _)).trans hc
  have hq : |⟪z.normal (i+1),dq w u (i+1)⟫| ≤ R*E*gap w u (i+1) := by
    have h₁ := (data hw hi hr hR).1.trans (mul_le_mul_of_nonneg_left he hp.le)
    have h₂ := (data hu hi hr hR).1.trans (mul_le_mul_of_nonneg_left hf hp.le)
    rw [Orbit.normal,hw.radius hi] at h₁
    rw [Orbit.normal,hu.radius hi] at h₂
    exact (chord_mid (by rw [w.radial_norm,u.radial_norm,hw.radius hi,hu.radius hi]) h₁ h₂).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
  have h₀ := jump_error hw hu hi hr hR he hf
  have h₁ := (jump_tangent z _ (dq w u (i+1)) hr hc).trans
    (mul_le_mul_of_nonneg_left hq (by positivity))
  rw [turn_identity]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  have h₃ := (projected_chord z i (dq w u (i+1))).trans
    (mul_le_mul_of_nonneg_left hq (by norm_num))
  have h₄ := (X.le_of_opNorm_le hx _).trans (mul_le_mul_of_nonneg_left h₃ hp.le)
  have h₅ := le_mul_of_one_le_left
    (by have := gap_nonneg w u (i+1); positivity : 0 ≤ R^2*E*gap w u (i+1)) hH
  linarith only [h₀,h₁,h₄,h₅]

end Flows.Billiards3D.Section.Curvature
end
