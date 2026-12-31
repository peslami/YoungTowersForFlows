import Flows.Billiards3D.Endpoints.Beam

/-! # Lower bounds for the Jacobian of a point source -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {A : Op} {a : ℝ}

/-- A determinant bound in any direction.
The operator has three eigenvalues at least a. -/
theorem det_bound (ha : 0 < a) (hs : A.toLinearMap.IsSymmetric)
    (hl : ∀ x, a * ‖x‖^2 ≤ ⟪x,A x⟫) :
    a^3 ≤ LinearMap.det A.toLinearMap ∧
    ∀ x, a^2 * ⟪x,A x⟫ ≤ LinearMap.det A.toLinearMap * ‖x‖^2 := by
  have hn : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let e := hs.eigenvectorBasis hn
  let f := hs.eigenvalues hn
  have he (i : Fin 3) : A (e i) = f i • e i := hs.apply_eigenvectorBasis hn i
  have hm (i : Fin 3) : a ≤ f i := by
    have h := hl (e i)
    rwa [he,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one,
      one_pow,mul_one,mul_one] at h
  have hd : LinearMap.det A.toLinearMap = ∏ i, f i := hs.det_eq_prod_eigenvalues hn
  rw [hd]
  constructor
  · simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 3 => a)
      (g := f) (fun _ _ => ha.le) (fun i _ => hm i))
  intro x
  rw [← e.sum_inner_mul_inner x (A x),← e.sum_sq_inner_right x,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h₂ : a^2 ≤ ∏ j ∈ Finset.univ.erase i, f j := by
    simpa [Finset.card_erase_of_mem hi] using
      (Finset.prod_le_prod₀ (s := Finset.univ.erase i) (f := fun _ => a)
        (g := f) (fun _ _ => ha.le) (fun j _ => hm j))
  have hs' : ⟪A (e i),x⟫ = ⟪e i,A x⟫ := hs _ _
  rw [← hs',he,real_inner_smul_left,real_inner_comm (e i) x,
    ← Finset.mul_prod_erase _ f hi]
  calc
    _ = (f i * a^2) * ⟪e i,x⟫^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (ha.le.trans (hm i))) (sq_nonneg _)
variable {v : E3}

/-- Expand pair. -/
theorem expand_pair (hv : ‖v‖ = 1) (hx : across v v A) (x y : E3) :
    ⟪x,expand v v A y⟫ = ⟪transverse v x,A (transverse v y)⟫ + ⟪v,x⟫ * ⟪v,y⟫ := by
  rw [expand_apply,inner_add_right,real_inner_smul_right,real_inner_comm v x,
    show transverse v x = x - ⟪v,x⟫ • v from rfl,inner_sub_left,
    real_inner_smul_left,hx _ (plane_range hv y)]
  ring

/-- The determinant of a positive plane map.
The absolute determinant used for area agrees with the signed one. -/
theorem area_bound (hv : ‖v‖ = 1) (hx : across v v A)
    (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hl : ∀ x, ⟪v,x⟫ = 0 → a * ‖x‖^2 ≤ ⟪x,A x⟫) :
    area v v A = LinearMap.det (expand v v A).toLinearMap ∧
    a^3 ≤ area v v A ∧ ∀ x, ⟪v,x⟫ = 0 → a^2 * ⟪x,A x⟫ ≤ area v v A * ‖x‖^2 := by
  have h₁ : (expand v v A).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪expand v v A x,y⟫ = ⟪x,expand v v A y⟫
    rw [real_inner_comm,expand_pair hv hx,expand_pair hv hx,← hs,
      real_inner_comm (transverse v x) (A (transverse v y)),mul_comm]
  have h₂ (x : E3) : a * ‖x‖^2 ≤ ⟪x,expand v v A x⟫ := by
    have h := expand_pair hv (A := 1) (fun _ h => h) x x
    rw [expand_eq (show (1:Op) v = v from rfl),one_apply_eq_self,one_apply_eq_self,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    rw [h,mul_add,expand_pair hv hx]
    exact add_le_add (hl _ (plane_range hv x)) (mul_le_of_le_one_left (mul_self_nonneg _) ha')
  obtain ⟨h₃,h₄⟩ := det_bound ha h₁ h₂
  rw [area,abs_of_pos ((by positivity : 0 < a^3).trans_le h₃)]
  refine ⟨rfl,h₃,fun x hx' => ?_⟩
  have h := h₄ x
  rwa [expand_apply,hx',zero_smul,add_zero,transverse,hx',zero_smul,sub_zero] at h
variable {T : Table} (z : Orbit T) (i : ℤ)

/-- Signed flight determinant and directional gain. -/
theorem stretch_bound (n : ℕ) :
    stretch z i n =
      LinearMap.det (expand (z.v i) (z.v i) (1+z.length i • out z i n)).toLinearMap ∧
    1 ≤ stretch z i n ∧ ∀ x, ⟪z.v i,x⟫ = 0 →
      ‖x‖^2 + z.length i * ⟪x,J z i x⟫ ≤ stretch z i n * ‖x‖^2 := by
  have hl := z.length_pos i
  have hf := out_form z i n
  let A : Op := 1+z.length i • out z i n
  have hs (x y : E3) : ⟪A x,y⟫ = ⟪x,A y⟫ := by
    simp only [A,add_apply,smul_apply,one_apply_eq_self,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hf.symm]
  have hb (x : E3) : ⟪x,A x⟫ = ‖x‖^2 + z.length i * ⟪x,out z i n x⟫ := by
    rw [show A x = x + z.length i • out z i n x from rfl,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hm (x : E3) (_ : ⟪z.v i,x⟫ = 0) : 1 * ‖x‖^2 ≤ ⟪x,A x⟫ := by
    rw [hb,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hl.le (hf.pos x))
  obtain ⟨hd,ha,hp⟩ := area_bound (z.v_unit i) (across_flight z i n) hs one_pos le_rfl hm
  rw [one_pow] at ha
  refine ⟨hd,ha,fun x hx => ?_⟩
  have h := hp _ hx
  rw [one_pow,one_mul,hb,out,theta_pair] at h
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ((K_form z i n).pos _)) hl.le)) h

/-- Eigenvalue of the wall jump in the projected normal direction. -/
theorem jump_eta :
    ⟪eta z i,J z i (eta z i)⟫ = 2/(z.radius i*z.cosine i) * ‖eta z i‖^2 := by
  rw [J_pair,real_inner_self_eq_norm_sq,eta_norm_sq]
  have hc := z.cosine_pos i
  have hr := z.radius_pos i
  field_simp
  ring
/-- Jac pos. -/
theorem jac_pos (n : ℕ) : 0 < jac z i n := by
  rw [jac_prod]
  exact mul_pos (pow_pos (z.length_pos _) _)
    (Finset.prod_pos fun j _ => one_pos.trans_le (stretch_bound z _ j).2.1)

/-- The intervening plane map has positive determinant. -/
theorem separation_det (hT : T.FiniteHorizon) (d : Control T) (m n : ℕ) :
    separationArea z i m n =
      LinearMap.det (expand (z.v i) (z.v i) (out z i m - future z i n)).toLinearMap ∧
    (min 1 (2*(bound d)⁻¹))^3 ≤ separationArea z i m n := by
  have hs (x y : E3) :
      ⟪(out z i m - future z i n) x,y⟫ = ⟪x,(out z i m - future z i n) y⟫ := by
    rw [future,sub_neg_eq_add,add_apply,add_apply,inner_add_left,inner_add_right,
      (out_form _ _ _).symm,(K_form _ _ _).symm]
  have ha := lt_min one_pos (mul_pos two_pos (inv_pos.mpr (bound_pos d)))
  have h := area_bound (z.v_unit i) (across_gap z i m n) hs ha (min_le_left _ _)
    (fun x _ => (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (separation hT d z i m n x).2.2)
  exact ⟨h.1,h.2.1⟩

variable (d : Control T)

/-- A lower bound for one flight including its cosine.
The initial flight also costs the square of the minimum flight length. -/
def gain := min (d.δ^2) (min 1 (2*d.δ/d.R))

/-- Gain pos. -/
theorem gain_pos : 0 < gain d :=
  lt_min (pow_pos d.gap.1 _) (lt_min one_pos (div_pos (mul_pos two_pos d.gap.1) d.radius_pos))

/-- Cosine times transverse area gain. -/
theorem gain_le (n : ℕ) : gain d ≤ z.cosine i * stretch z i n := by
  have hl := z.length_pos i
  have hc := z.cosine_pos i
  have hr := z.radius_pos i
  have h := stretch_bound z i n
  refine (min_le_right _ _).trans ?_
  by_cases he : eta z i = 0
  · have h₁ := eta_norm_sq z i
    rw [he,norm_zero] at h₁
    have h₂ : z.cosine i = 1 := by nlinarith only [hc,h₁]
    rw [h₂,one_mul]
    exact (min_le_left _ _).trans h.2.1
  have h₁ := h.2.2 _ (eta_orthogonal z i)
  rw [jump_eta,← mul_assoc] at h₁
  have h₂ := le_of_mul_le_mul_right ((le_add_of_nonneg_left (sq_nonneg _)).trans h₁)
    (pow_pos (norm_pos_iff.mpr he) _)
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ 2*z.length i/z.radius i := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (d.lower z i) two_pos.le)
        hr (d.radius _)
    _ = z.cosine i * (z.length i * (2/(z.radius i*z.cosine i))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hc.le
/-- Transverse gain. -/
theorem transverse_gain (n : ℕ) :
    gain d ^ (n+1) * (∏ j ∈ Finset.range n, (z.cosine (i+j+1))⁻¹) ≤ jac z i n := by
  induction n with
  | zero =>
    rw [jac_zero,Finset.prod_range_zero,mul_one,pow_one]
    exact (min_le_left _ _).trans (pow_le_pow_left₀ d.gap.1.le (d.lower z i) _)
  | succ n ih =>
    rw [jac_succ,pow_succ,Finset.prod_range_succ,mul_mul_mul_comm]
    have h : gain d * (z.cosine (i+n+1))⁻¹ ≤ stretch z (i+n+1) n := by
      rw [← div_eq_mul_inv,div_le_iff₀' (z.cosine_pos _)]
      exact gain_le z _ d n
    exact mul_le_mul ih h (mul_nonneg (gain_pos d).le (inv_pos.mpr (z.cosine_pos _)).le)
      (jac_pos z i n).le

/-- Endpoints, inverse cosines through the final collision.
The final sphere carries its ordinary area element. -/
theorem jac_gain (n : ℕ) :
    gain d ^ (n+1) * (∏ j ∈ Finset.range (n+1), (z.cosine (i+j+1))⁻¹) ≤
      jac z i n / z.cosine (i+n+1) := by
  rw [Finset.prod_range_succ,← mul_assoc,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (transverse_gain z i d n) (inv_pos.mpr (z.cosine_pos _)).le

end Flows.Billiards3D.Section.Curvature
