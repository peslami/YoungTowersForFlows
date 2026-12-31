import Flows.Billiards3D.Geometry.Jump

/-! # Transfer of the deviation through a single free flight -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ}
    {R H E : ℝ}

/-- Flight error in the reference transverse plane. -/
def drift (z w u : Orbit T) (i : ℤ) :=
  transverse (z.v i) (dq w u (i+1)) -
    (transverse (z.v i) (dq w u i) + z.length i • dv w u i)

/-- Drift split. -/
theorem drift_split (z : Orbit T) (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    drift z w u i = (u.length i - z.length i) • dv w u i +
      u.length i • (transverse (z.v i) (dv w u i) - dv w u i) +
      (u.length i - w.length i) • transverse (z.v i) (dv z w i) := by
  have hx : transverse (z.v i) (dv z w i) = transverse (z.v i) (w.v i) := by
    rw [dv,transverse.sub,transverse.self (z.v_unit i),sub_zero]
  rw [drift,h.flight hi hj,hx,dv,transverse.add,transverse.sub,
    transverse.smul,transverse.smul,transverse.sub]
  module

/-- Drift bound. -/
theorem drift_bound (hw : Agree z w A) (hu : Agree z u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    (he : gap z w i ≤ E) (hf : gap z u i ≤ E) (hf' : gap z u (i+1) ≤ E)
    (hL : u.length i ≤ R) :
    ‖drift z w u i‖ ≤ (R+3)*E*(gap w u i + gap w u (i+1)) := by
  have hp := (u.length_pos _).trans_le hL
  have hE := (gap_nonneg _ _ _).trans he
  have hv : ‖dv z w i‖ ≤ E := (le_add_of_nonneg_left (norm_nonneg _)).trans he
  have ht : ‖dv z u i‖ ≤ E := (le_add_of_nonneg_left (norm_nonneg _)).trans hf
  have hq : |u.length i-z.length i| ≤ 2*E := by
    rw [two_mul]
    exact (hu.time hi hj).trans (add_le_add
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hf)
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hf'))
  have ha : ‖transverse (z.v i) (dv w u i) - dv w u i‖ ≤ E*‖dv w u i‖ := by
    rw [transverse,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,z.v_unit,
      Real.norm_eq_abs,mul_one]
    exact chord_mid (r := 1) ((w.v_unit i).trans (u.v_unit i).symm)
      (by rwa [one_smul]) (by rwa [one_smul])
  have h := hw.symm.trans hu
  rw [drift_split z h hi hj]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (u.length_pos i)]
  have h₁ := mul_le_mul_of_nonneg_right hq (norm_nonneg (dv w u i))
  have h₂ := mul_le_mul hL ha (norm_nonneg _) hp.le
  have h₃ := mul_le_mul (h.time hi hj) ((transverse.norm_le _ (z.v_unit i)).trans hv)
    (norm_nonneg _) (by positivity)
  unfold diff at h₃
  unfold gap
  have h₄ : 0 ≤ R*E*(‖dq w u i‖ + ‖dq w u (i+1)‖ + ‖dv w u (i+1)‖) := by positivity
  have h₅ : 0 ≤ E*(2*‖dq w u i‖ + ‖dv w u i‖ + 2*‖dq w u (i+1)‖ + 3*‖dv w u (i+1)‖) :=
    by positivity
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Flows.Billiards3D.Section.Curvature
end

/- One contraction at a reference point. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ}
    {R H E : ℝ}

/-- Flight identity. -/
theorem flight_identity (z w u : Orbit T) (i : ℤ) (n : ℕ) :
    arriving z w u i (K z (i+1) (n+1)) =
      pull z i n (departing z w u i (out z i n)) - K z (i+1) (n+1) (drift z w u i) := by
  have h := out_form z i n
  have hv := (z.length_pos i).le
  have h₁ : pull z i n (dv w u i) = dv w u i - z.length i • K z (i+1) (n+1) (dv w u i) := by
    rw [pull,h.transport hv,sub_apply,smul_apply,K_step]
    rfl
  have h₂ (x : E3) : pull z i n (out z i n x) = K z (i+1) (n+1) x := by
    rw [K_step,← h.commute hv,mul_apply_eq_comp,pull]
  rw [arriving,departing,drift,map_sub,h₁,h₂,map_sub,map_add,map_smul]
  abel

/-- The norm of the residual after one flight and reflection. -/
theorem step_error (d : Control T) (hw : Agree z w A) (hu : Agree z u A)
    (hi : i ∈ A) (hj : i+1 ∈ A)
    (he : gap z w i ≤ E) (he' : gap z w (i+1) ≤ E)
    (hf : gap z u i ≤ E) (hf' : gap z u (i+1) ≤ E)
    (hR : 1 ≤ R) (hr : (z.radius (i+1))⁻¹ ≤ R) (hl : d.L ≤ R) (hd : d.δ⁻¹ ≤ R)
    (hc : (z.cosine (i+1))⁻¹ ≤ H) (n : ℕ) :
    ‖departing z w u (i+1) (out z (i+1) (n+1))‖ ≤
      factor d * ‖departing z w u i (out z i n)‖ +
      18*R^2*H*E*(gap w u i + gap w u (i+1)) := by
  have hp := zero_lt_one.trans_le hR
  have hE := (gap_nonneg _ _ _).trans he
  have hH := ((one_le_inv₀ (z.cosine_pos _)).mpr (z.cosine_le_one _)).trans hc
  have h0 := (K_upper d z (i+1) (n+1)).trans hd
  have h₁ := turn_error hw hu hj hr hR he' hf' hc _ h0
  have h₂ : ‖arriving z w u i (K z (i+1) (n+1))‖ ≤
      factor d * ‖departing z w u i (out z i n)‖ + R*((R+3)*E*(gap w u i + gap w u (i+1))) := by
    rw [flight_identity]
    exact (norm_sub_le _ _).trans (add_le_add
      ((pull z i n).le_of_opNorm_le (pull_bound d z i n) _)
      (((K _ _ _).le_of_opNorm_le h0 _).trans (mul_le_mul_of_nonneg_left
        (drift_bound hw hu hi hj he hf hf' ((d.upper u _).trans hl)) hp.le)))
  rw [← reflect_isometry (z.normal_unit (i+1))]
  refine (norm_le_norm_sub_add _ (arriving z w u i (K z (i+1) (n+1)))).trans
    ((add_le_add h₁ h₂).trans ?_)
  have hs := gap_nonneg w u i
  have ht := gap_nonneg w u (i+1)
  have h₃ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le hR)
    (show 0 ≤ E*(gap w u i + gap w u (i+1)) by positivity)
  have h₄ := le_mul_of_one_le_left
    (by positivity : 0 ≤ R^2*E*(gap w u i + gap w u (i+1))) hH
  linarith only [h₃,h₄,show 0 ≤ R^2*H*E*gap w u i by positivity]

end Flows.Billiards3D.Section.Curvature
end
