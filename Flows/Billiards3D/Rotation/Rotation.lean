import Flows.Billiards3D.Geometry.Compare

/-! # Rotations between the incoming transverse planes -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

/-- Rotation along a pair of unit vectors.
Reflect first perpendicular to the initial vector and then
perpendicular to the bisector. -/
def bisector (p q : E3) := ‖p+q‖⁻¹ • (p+q)
/-- Rotate. -/
def rotate (p q : E3) : Op := reflect (bisector p q) * reflect p
/-- Undo. -/
def undo (p q : E3) : Op := reflect p * reflect (bisector p q)

variable {p q : E3}

/-- Bisector unit. -/
theorem bisector_unit (h : p+q ≠ 0) : ‖bisector p q‖ = 1 := by
  have hp := norm_pos_iff.mpr h
  rw [bisector,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

/-- Bisector close. -/
theorem bisector_close (hp : ‖p‖ = 1) (h : p+q ≠ 0) :
    ‖bisector p q - p‖ ≤ ‖q-p‖ := by
  have he : ‖p+q‖ • bisector p q = p+q := by
    rw [bisector,smul_smul,mul_inv_cancel₀ (norm_pos_iff.mpr h).ne',one_smul]
  have hu : ‖p+p‖ = 2 := by
    rw [← two_smul ℝ p,norm_smul,hp,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_one]
  have ht := abs_norm_sub_norm_le (p+p) (p+q)
  rw [hu,add_sub_add_left_eq_sub,norm_sub_rev] at ht
  have hv : (2:ℝ) • (bisector p q - p) =
      (2-‖p+q‖) • bisector p q + (q-p) := by
    rw [smul_sub,sub_smul,he,two_smul ℝ p]
    abel
  have hb := (congrArg norm hv).trans_le (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
    Real.norm_eq_abs,bisector_unit h,mul_one] at hb
  linarith only [hb,ht]

/-- Rotate velocity. -/
theorem rotate_velocity (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : p+q ≠ 0) :
    rotate p q p = q := by
  have hn := norm_pos_iff.mpr h
  have he : 2 * ⟪bisector p q,p⟫ = ‖p+q‖ := by
    rw [bisector,real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,hp]
    have hs := norm_add_sq_real p q
    rw [hp,hq,real_inner_comm q p] at hs
    field_simp
    linarith only [hs]
  have hv : reflect p p = -p := by
    rw [reflect_apply,real_inner_self_eq_norm_sq,hp,one_pow,mul_one,two_smul]
    abel
  rw [rotate,mul_apply_eq_comp,hv,map_neg,reflect_apply,he,bisector,smul_smul,
    mul_inv_cancel₀ hn.ne',one_smul]
  abel

/-- Rotate fixed. -/
theorem rotate_fixed {x : E3} (hp : ⟪p,x⟫ = 0) (hq : ⟪q,x⟫ = 0) : rotate p q x = x := by
  have ht : ⟪bisector p q,x⟫ = 0 := by
    rw [bisector,real_inner_smul_left,inner_add_left,hp,hq,add_zero,mul_zero]
  simp only [rotate,mul_apply_eq_comp,reflect_apply,hp,mul_zero,zero_smul,
    sub_zero,ht]

/-- Rotate undo. -/
theorem rotate_undo (hp : ‖p‖ = 1) (h : p+q ≠ 0) : rotate p q * undo p q = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [rotate,undo,mul_apply_eq_comp,reflect_twice hp,reflect_twice (bisector_unit h)]
  rfl

/-- Undo rotate. -/
theorem undo_rotate (hp : ‖p‖ = 1) (h : p+q ≠ 0) : undo p q * rotate p q = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [rotate,undo,mul_apply_eq_comp,reflect_twice hp,reflect_twice (bisector_unit h)]
  rfl

/-- Rotate norm. -/
theorem rotate_norm (hp : ‖p‖ = 1) (h : p+q ≠ 0) (x : E3) : ‖rotate p q x‖ = ‖x‖ := by
  rw [rotate,mul_apply_eq_comp,reflect_isometry (bisector_unit h),reflect_isometry hp]

/-- Rotate close. -/
theorem rotate_close (hp : ‖p‖ = 1) (h : p+q ≠ 0) :
    ‖rotate p q - 1‖ ≤ 4*‖q-p‖ ∧ ‖undo p q - 1‖ ≤ 4*‖q-p‖ := by
  have hh := (reflect_difference (bisector_unit h) hp).trans
    (mul_le_mul_of_nonneg_left (bisector_close hp h) (by norm_num))
  have hv : reflect p * reflect p = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    exact reflect_twice hp x
  constructor
  · rw [rotate,← hv,← sub_mul]
    exact (contraction_right (reflect_norm hp) _).trans hh
  rw [undo,← hv,← mul_sub]
  exact (contraction_left (reflect_norm hp) _).trans hh

end Flows.Billiards3D.Section.Curvature
end

/- The bisector exists on every shared flight. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Difference between consecutive centers. -/
def centers (w : Orbit T) (i : ℤ) :=
  T.ctr (w.ball (i+1)).1 (w.ball (i+1)).2 - T.ctr (w.ball i).1 (w.ball i).2

/-- Centers eq. -/
theorem centers_eq (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    centers u i = centers w i := by
  obtain ⟨a,ha⟩ := agree_iff.mp h
  unfold centers
  rw [(ha i hi).1,(ha i hi).2,(ha (i+1) hj).1,(ha (i+1) hj).2,
    Table.ctr_add_lattice,Table.ctr_add_lattice,add_sub_add_right_eq_sub]

/-- Center direction. -/
theorem center_direction (w : Orbit T) (i : ℤ) : 0 < ⟪w.v i,centers w i⟫ := by
  have hn (k : ℤ) : w.radial k = w.radius k • w.normal k := by
    rw [Orbit.normal,smul_smul,mul_inv_cancel₀ (w.radius_pos _).ne',one_smul]
  have he : centers w i = w.length i • w.v i + w.radial i - w.radial (i+1) := by
    unfold centers Orbit.radial
    rw [w.flight]
    abel
  rw [he,hn,hn,inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,w.v_unit,
    w.incoming_cosine,mul_neg,sub_neg_eq_add]
  have hp : 0 < ⟪w.v i,w.normal i⟫ := w.cosine_pos i
  have := w.radius_pos i
  have := w.radius_pos (i+1)
  have := w.length_pos i
  have := w.cosine_pos (i+1)
  positivity

/-- Common incoming velocities cannot be opposite. -/
theorem bisector_nonzero (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    w.v i + u.v i ≠ 0 := by
  have hu := center_direction u i
  rw [centers_eq h hi hj] at hu
  have ht := add_pos (center_direction w i) hu
  rw [← inner_add_left] at ht
  intro he
  rw [he,inner_zero_left] at ht
  exact lt_irrefl _ ht

/-- The earlier source transported to the other incoming plane. -/
def transported (w u : Orbit T) (i : ℤ) (n : ℕ) :=
  rotate (w.v (i-1)) (u.v (i-1)) * K w i n * undo (w.v (i-1)) (u.v (i-1))

/-- Rotate error. -/
theorem rotate_error {p q : E3} (hp : ‖p‖ = 1) (h : p+q ≠ 0) (X : Op) :
    ‖rotate p q * X * undo p q - X‖ ≤ 8*‖q-p‖*‖X‖ := by
  obtain ⟨h₁,h₂⟩ := rotate_close hp h
  have hu : ‖undo p q‖ ≤ 1 := (contraction_left (reflect_norm hp) _).trans
    (reflect_norm (bisector_unit h))
  have he : rotate p q * X * undo p q - X =
      (rotate p q - 1) * X * undo p q + X * (undo p q - 1) := by
    rw [sub_mul,sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [he]
  have hh := (contraction_right hu ((rotate p q - 1)*X)).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
  have ht := (norm_mul_le X (undo p q - 1)).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add hh ht).trans_eq (by ring))

/-- Plane error. -/
theorem plane_error (d : Control T) (n m : ℕ) (h : Agree w u (Icc (i-↑(n+1)) i)) :
    ‖transported w u i m - K w i m‖ ≤
      (8*d.δ⁻¹ / factor d) * weighted d w u i (n+1) := by
  have he := bisector_nonzero h (by rw [mem_Icc]; omega : i-1 ∈ Icc (i-↑(n+1)) i)
    (by rw [mem_Icc]; omega)
  have hv : ‖dv w u (i-1)‖ ≤ cost w u (i-1) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (gap_cost _ _ _)
  have hh := (rotate_error (w.v_unit _) he (K w i m)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8))
      (K_upper d w i m) (norm_nonneg _) (mul_nonneg (by norm_num) (cost_nonneg _ _ _)))
  have ht := weighted_step d w u (i-1) n
  rw [sub_add_cancel] at ht
  have hp := factor_pos d
  refine hh.trans ?_
  rw [ht,div_mul_eq_mul_div,le_div_iff₀ hp]
  have hd := (inv_pos.mpr d.gap.1).le
  linarith only [mul_nonneg hd (cost_nonneg w u i),
    mul_le_mul_of_nonneg_left (cost_le d w u (i-1) n) (mul_nonneg hd hp.le)]

end Flows.Billiards3D.Section.Curvature
end

/- Common constants after rotation. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

/-- The common statements of the curvature estimates.
The number n+1 is the distance in collisions to the source, or to
the beginning of the common interval for the two earlier sources. -/
structure Estimates {T : Table} (d : Control T) (C : ℝ) : Prop where
  one : 1 ≤ C
  positive : 0 < factor d
  smaller : factor d < 1
  lower : 0 < (bound d)⁻¹
  form : ∀ (w : Orbit T) (i : ℤ) (n : ℕ) (x : E3),
    (bound d)⁻¹ * ‖x‖^2 ≤ ⟪x,K w i n x⟫ ∧ ⟪x,K w i n x⟫ ≤ (4*offset T)⁻¹ * ‖x‖^2
  contraction : ∀ (w : Orbit T) (i : ℤ) (n : ℕ), ‖pull w i n‖ ≤ factor d
  unstable : ∀ (w : Orbit T) (i : ℤ), ∃ U : Op, Tendsto (out w i) atTop (𝓝 U)
  source : ∀ (w : Orbit T) (i : ℤ) (n m : ℕ), n ≤ m →
    ‖K w i n - K w i m‖ ≤ C * factor d ^ (n+1)
  equal : ∀ (w u : Orbit T) (i : ℤ) (n : ℕ), Agree w u (Icc (i-↑(n+1)) i) →
    ‖transported w u i n - K u i n‖ ≤ C * weighted d w u i (n+1)
  earlier : ∀ (w u : Orbit T) (i : ℤ) (n m p : ℕ), n < m → n < p →
    Agree w u (Icc (i-↑(n+1)) i) →
    ‖transported w u i m - K u i p‖ ≤ C * weighted d w u i (n+1) + C * factor d ^ (n+1)
  single : ∀ (w u : Orbit T) (i : ℤ) (m p : ℕ) (P Q : Op), ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 →
    ‖P * K w i m * Q - K u i p‖ ≤ C

/-- Estimates for the point source recurrence.
For a single collision any isometric identification of transverse
planes is allowed. -/
theorem estimates {T : Table} (hT : T.FiniteHorizon) (hc : Orbit.Incidence T) :
    ∃ (d : Control T) (C : ℝ), Estimates d C := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT hc
  obtain ⟨R',_,hR'⟩ := inverse_radius_bound T
  let R := max 1 R'
  have hR : 1 ≤ R := le_max_left _ _
  have hr : ∀ j, (T.radius j)⁻¹ ≤ R := fun j => (hR' j).trans (le_max_right _ _)
  let C := max (max 1 (2*d.δ⁻¹ / factor d)) (max (2*d.δ⁻¹)
    (8*d.δ⁻¹ / factor d + coeff d R))
  have h₁ : max 1 (2*d.δ⁻¹ / factor d) ≤ C := le_max_left _ _
  have h₂ : 2*d.δ⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 8*d.δ⁻¹ / factor d + coeff d R ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hp := (factor_pos d).le
  refine ⟨d,C,(le_max_left _ _).trans h₁,factor_pos d,factor_lt d,inv_pos.mpr (bound_pos d),
    K_bound d hT,pull_bound d,converges d,?_,?_,?_,?_⟩
  · intro w i n m hnm
    exact (source_bound d w i n m hnm).trans (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp _))
  · intro w u i n h
    have hh := compare_source d hR hr n h
    rw [norm_sub_rev] at hh
    have ht := (norm_sub_le_norm_sub_add_norm_sub (transported w u i n) (K w i n) (K u i n)).trans
      (add_le_add (plane_error d n n h) hh)
    rw [← add_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right h₃ (weighted_nonneg _ _ _ _ _))
  · intro w u i n m p hm hp' h
    have hh := compare_earlier d hR hr (n+1) p m hp' hm h
    rw [norm_sub_rev] at hh
    have ht := (norm_sub_le_norm_sub_add_norm_sub (transported w u i m) (K w i m) (K u i p)).trans
      (add_le_add (plane_error d n m h) hh)
    rw [← add_assoc,← add_mul] at ht
    exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right h₃ (weighted_nonneg _ _ _ _ _))
      (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp _)))
  intro w u i m p P Q hP hQ
  have ht := ((contraction_right hQ (P * K w i m)).trans (contraction_left hP _)).trans
    (K_upper d w i m)
  rw [two_mul] at h₂
  exact (norm_sub_le _ _).trans ((add_le_add ht (K_upper d u i p)).trans h₂)

end Flows.Billiards3D.Section.Curvature
end
