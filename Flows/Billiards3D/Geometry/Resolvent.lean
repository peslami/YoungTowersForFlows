import Flows.Billiards3D.Geometry.Chord

/-! # Curvature along free flights.
All operators have the ambient Euclidean space as their domain.
The restriction to the transverse plane will be invariant -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

/-- Free flight on a symmetric positive operator.
V is the inverse of the map from the initial transverse position
to its position after a flight. The new curvature is advance. -/
abbrev Op := E3 →L[ℝ] E3

/-- V. -/
def V (t : ℝ) (A : Op) : Op := Ring.inverse (1 + t • A)
/-- Advance. -/
def advance (t : ℝ) (A : Op) := A * V t A

/-- Form. -/
structure Form (A : Op) : Prop where
  symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫
  pos : ∀ x, 0 ≤ ⟪x,A x⟫

/-- Lower. -/
def Lower (A : Op) (s : ℝ) : Prop := ∀ x, ‖x‖^2 ≤ s * ⟪x,A x⟫

variable {A B : Op} {t s : ℝ}

/-- Unit. -/
theorem Form.unit (h : Form A) (ht : 0 ≤ t) : IsUnit (1 + t • A) := by
  let L : Op := 1 + t • A
  have he (x : E3) (hx : L x = 0) : x = 0 := by
    change x + t • A x = 0 at hx
    have hh := congrArg (fun y => ⟪x,y⟫) hx
    simp only [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right,
      inner_zero_right] at hh
    exact norm_eq_zero.mp (by nlinarith only [hh,mul_nonneg ht (h.pos x)])
  have hi : Function.Injective L := by
    intro x y hh
    exact sub_eq_zero.mp (he _ (by rw [map_sub,hh,sub_self]))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi⟩

/-- Resolve. -/
theorem Form.resolve (h : Form A) (ht : 0 ≤ t) (x : E3) :
    V t A x + t • advance t A x = x := by
  have he := Ring.mul_inverse_cancel _ (h.unit ht)
  exact congrArg (fun L : Op => L x) he

/-- Pullback. -/
theorem Form.pullback (h : Form A) (ht : 0 ≤ t) (x : E3) :
    V t A (x + t • A x) = x := by
  have he := Ring.inverse_mul_cancel _ (h.unit ht)
  exact congrArg (fun L : Op => L x) he

/-- Symmetry and positivity after a flight. -/
theorem Form.flight (h : Form A) (ht : 0 ≤ t) : Form (advance t A) := by
  constructor
  · intro x y
    calc
      _ = ⟪advance t A x,V t A y + t • advance t A y⟫ := by rw [h.resolve ht y]
      _ = ⟪V t A x + t • advance t A x,advance t A y⟫ := by
        rw [inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left]
        exact congrArg (· + t * ⟪advance t A x,advance t A y⟫) (h.symm (V t A x) (V t A y))
      _ = _ := by rw [h.resolve ht x]
  intro x
  have hb : 0 ≤ ⟪V t A x,advance t A x⟫ := h.pos _
  have hp : 0 ≤ ⟪V t A x + t • advance t A x,advance t A x⟫ := by
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact add_nonneg hb (mul_nonneg ht (sq_nonneg _))
  rwa [h.resolve ht x] at hp

/-- The upper bound by the inverse flight length. -/
theorem Form.upper (h : Form A) (ht : 0 < t) : ‖advance t A‖ ≤ t⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr ht).le (fun x => ?_)
  apply extract_norm ht (norm_nonneg _) (norm_nonneg _)
  have hb : 0 ≤ ⟪V t A x,advance t A x⟫ := h.pos _
  have hf := (le_abs_self _).trans (abs_real_inner_le_norm x (advance t A x))
  have he : ⟪V t A x + t • advance t A x,advance t A x⟫ = ⟪x,advance t A x⟫ := by
    rw [h.resolve ht.le x]
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  linarith only [hb,hf,he]

/-- Contraction of the inverse displacement. -/
theorem Form.contract (h : Form A) (ht : 0 < t) (hs : 0 < s) (hl : Lower A s) :
    ‖V t A‖ ≤ s / (s+t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have he : ⟪V t A x,V t A x + t • advance t A x⟫ = ⟪V t A x,x⟫ := by rw [h.resolve ht.le x]
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  have hb : ‖V t A x‖^2 ≤ s * ⟪V t A x,advance t A x⟫ := hl (V t A x)
  have hf := (le_abs_self _).trans (abs_real_inner_le_norm (V t A x) x)
  rw [div_eq_inv_mul,mul_assoc]
  apply extract_norm (add_pos hs ht) (norm_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb ht.le,
    mul_le_mul_of_nonneg_left (he.trans_le hf) hs.le]

/-- The reciprocal lower bound increases by at most one flight length. -/
theorem Form.lower (h : Form A) (ht : 0 < t) (hs : 0 < s) (hl : Lower A s) :
    Lower (advance t A) (s+t) := by
  intro x
  have he : ⟪x,V t A x + t • advance t A x⟫ = ⟪x,x⟫ := by rw [h.resolve ht.le x]
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  have hb := (V t A).le_opNorm x
  have hf := (le_abs_self _).trans (abs_real_inner_le_norm x (V t A x))
  have hp := hf.trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right (h.contract ht hs hl) (norm_nonneg _))) (norm_nonneg _))
  rw [div_mul_eq_mul_div,← mul_div_assoc] at hp
  have hh := (le_div_iff₀ (add_pos hs ht)).mp hp
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [hh,congrArg (fun a => a * (s+t)) he]

end Flows.Billiards3D.Section.Curvature
end

/- Dependence on the flight length and initial curvature. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {A B : Op} {t s : ℝ}

/-- Commute. -/
theorem Form.commute (h : Form A) (ht : 0 ≤ t) : V t A * A = advance t A := by
  apply ContinuousLinearMap.ext
  intro x
  have he : advance t A x + t • A (advance t A x) = A x := by
    change A (V t A x) + t • A (advance t A x) = A x
    rw [← map_smul,← map_add,h.resolve ht]
  rw [mul_apply_eq_comp,← he,h.pullback ht]

/-- Transport. -/
theorem Form.transport (h : Form A) (ht : 0 ≤ t) : V t A = 1 - t • advance t A := by
  apply ContinuousLinearMap.ext
  intro x
  exact (eq_sub_iff_add_eq.mpr (h.resolve ht x))

/-- Resolvent identity including unequal flights. -/
theorem Form.difference (h : Form A) (g : Form B) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    advance t A - advance s B =
      V t A * (A-B) * V s B + (s-t) • (advance t A * advance s B) := by
  rw [mul_sub,sub_mul,h.commute ht,mul_assoc (V t A) B]
  change _ = advance t A * V s B - V t A * advance s B + _
  rw [h.transport ht,g.transport hs,mul_sub,sub_mul,mul_one,one_mul]
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply,add_apply,
    smul_apply,mul_apply_eq_comp,map_smul,sub_smul]
  abel

/-- The two losses in the curvature comparison. -/
theorem Form.estimate (h : Form A) (g : Form B) (ht : 0 < t) (hs : 0 < s)
    {v δ : ℝ} (hv : 0 ≤ v) (hd : 0 < δ) (h₁ : δ ≤ t) (h₂ : δ ≤ s)
    (ha : ‖V t A‖ ≤ v) (hb : ‖V s B‖ ≤ v) :
    ‖advance t A - advance s B‖ ≤ v^2 * ‖A-B‖ + |s-t| * (δ⁻¹)^2 := by
  rw [h.difference g ht.le hs.le]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hx := (norm_mul_le (V t A) (A-B)).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    exact (norm_mul_le _ _).trans ((mul_le_mul hx hb (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  rw [norm_smul,Real.norm_eq_abs,sq]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg _)
  exact mul_le_mul ((h.upper ht).trans (inv_anti₀ hd h₁))
    ((g.upper hs).trans (inv_anti₀ hd h₂)) (norm_nonneg _) (inv_pos.mpr hd).le

end Flows.Billiards3D.Section.Curvature
end

/- Geometric reflection in the tangent plane. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

/-- Rank one form and reflection. -/
def rank (n : E3) : Op := (innerSL ℝ n).smulRight n
/-- Reflect. -/
def reflect (n : E3) : Op := 1 - (2:ℝ) • rank n

variable {n p : E3}

/-- Rank apply. -/
theorem rank_apply (n x : E3) : rank n x = ⟪n,x⟫ • n := rfl

/-- Reflect apply. -/
theorem reflect_apply (n x : E3) : reflect n x = x - (2 * ⟪n,x⟫) • n := by
  change x - (2:ℝ) • (⟪n,x⟫ • n) = _
  rw [smul_smul]

/-- Reflect symm. -/
theorem reflect_symm (n x y : E3) : ⟪reflect n x,y⟫ = ⟪x,reflect n y⟫ := by
  rw [reflect_apply,reflect_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x n]
  ring

/-- Reflect twice. -/
theorem reflect_twice (hn : ‖n‖ = 1) (x : E3) : reflect n (reflect n x) = x := by
  rw [reflect_apply,reflect_apply,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hn,show 2 * (⟪n,x⟫ - 2*⟪n,x⟫*1^2) = -(2*⟪n,x⟫) by ring,
    neg_smul]
  abel

/-- Reflect isometry. -/
theorem reflect_isometry (hn : ‖n‖ = 1) (x : E3) : ‖reflect n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,reflect_symm,reflect_twice hn]

/-- Reflect norm. -/
theorem reflect_norm (hn : ‖n‖ = 1) : ‖reflect n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [reflect_isometry hn,one_mul]

/-- Rank norm. -/
theorem rank_norm (hn : ‖n‖ ≤ 1) : ‖rank n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [rank_apply,norm_smul,Real.norm_eq_abs]
  have hc := (abs_real_inner_le_norm n x).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  exact (mul_le_mul hc hn (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

/-- Rank difference. -/
theorem rank_difference (hn : ‖n‖ ≤ 1) (hp : ‖p‖ ≤ 1) : ‖rank n - rank p‖ ≤ 2*‖n-p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have he : (rank n - rank p) x = ⟪n-p,x⟫ • n + ⟪p,x⟫ • (n-p) := by
    rw [sub_apply,rank_apply,rank_apply,inner_sub_left,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have ha := mul_le_mul (abs_real_inner_le_norm (n-p) x) hn (norm_nonneg _) (by positivity)
  have hb := mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm p x).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg (n-p))
  linarith only [ha,hb]

/-- Reflect difference. -/
theorem reflect_difference (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) :
    ‖reflect n - reflect p‖ ≤ 4*‖n-p‖ := by
  unfold reflect
  rw [sub_sub_sub_cancel_left,← smul_sub (2:ℝ) (rank p) (rank n),norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2),norm_sub_rev (rank p)]
  linarith only [rank_difference hn.le hp.le]

end Flows.Billiards3D.Section.Curvature
end

/- The spherical curvature jump. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} (w : Orbit T) (i : ℤ)

/-- The collision operators.
The jump on the transverse plane is extended to the velocity line
by its smaller eigenvalue. The reflection is taken in the tangent plane. -/
def eta := transverse (w.v i) (w.normal i)
/-- J. -/
def J : Op := (2*w.cosine i / w.radius i) • (1 : Op) +
    (2/(w.radius i*w.cosine i)) • rank (eta w i)
/-- Rho. -/
def rho := reflect (w.normal i)
/-- Theta. -/
def theta (A : Op) := rho w i * A * rho w i + J w i

/-- Eta norm sq. -/
theorem eta_norm_sq : ‖eta w i‖^2 = 1 - w.cosine i^2 := by
  unfold eta transverse Orbit.cosine
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (w.normal i) (w.v i),
    norm_smul,Real.norm_eq_abs,w.v_unit,w.normal_unit,mul_one,sq_abs]
  ring

/-- Eta norm. -/
theorem eta_norm : ‖eta w i‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [eta_norm_sq]
  linarith only [sq_nonneg (w.cosine i)]

/-- J pair. -/
theorem J_pair (x y : E3) :
    ⟪x,J w i y⟫ = (2*w.cosine i/w.radius i)*⟪x,y⟫ +
      (2/(w.radius i*w.cosine i))*⟪eta w i,x⟫*⟪eta w i,y⟫ := by
  change ⟪x,(2*w.cosine i/w.radius i) • y +
    (2/(w.radius i*w.cosine i)) • (⟪eta w i,y⟫ • eta w i)⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm x (eta w i)]
  ring

/-- J lower. -/
theorem J_lower (x : E3) :
    (2*w.cosine i/w.radius i)*‖x‖^2 ≤ ⟪x,J w i x⟫ := by
  rw [J_pair,real_inner_self_eq_norm_sq,mul_assoc _ ⟪eta w i,x⟫ _,← sq]
  exact le_add_of_nonneg_right (by have := w.cosine_pos i; have := w.radius_pos i; positivity)

/-- J symm. -/
theorem J_symm (x y : E3) : ⟪J w i x,y⟫ = ⟪x,J w i y⟫ := by
  rw [real_inner_comm,J_pair,J_pair,real_inner_comm x y]
  ring

variable {A B : Op}

/-- Reflection of a positive symmetric curvature.
The lower bound includes the contribution of the spherical wall. -/
theorem Form.reflection (ha : Form A) : Form (theta w i A) := by
  constructor
  · intro x y
    change ⟪reflect (w.normal i) (A (rho w i x)) + J w i x,y⟫ =
      ⟪x,reflect (w.normal i) (A (rho w i y)) + J w i y⟫
    rw [inner_add_left,inner_add_right,reflect_symm,← reflect_symm _ x,
      J_symm,ha.symm]
    rfl
  intro x
  change 0 ≤ ⟪x,reflect (w.normal i) (A (rho w i x)) + J w i x⟫
  rw [inner_add_right,← reflect_symm]
  have := w.cosine_pos i
  have := w.radius_pos i
  exact add_nonneg (ha.pos _) ((by positivity : 0 ≤ 2*w.cosine i/w.radius i*‖x‖^2).trans
    (J_lower w i x))

/-- Theta pair. -/
theorem theta_pair (A : Op) (x : E3) :
    ⟪x,theta w i A x⟫ = ⟪rho w i x,A (rho w i x)⟫ + ⟪x,J w i x⟫ := by
  change ⟪x,reflect (w.normal i) (A (rho w i x)) + J w i x⟫ = _
  rw [inner_add_right,← reflect_symm]
  rfl

/-- Reflection. -/
theorem Lower.reflection {s : ℝ} (hl : Lower A s) (hs : 0 ≤ s) :
    Lower (theta w i A) s := by
  intro x
  have hx : ‖rho w i x‖ = ‖x‖ := reflect_isometry (w.normal_unit i) x
  rw [theta_pair,← hx]
  exact (hl _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    ((by have := w.cosine_pos i; have := w.radius_pos i; positivity :
      0 ≤ 2*w.cosine i/w.radius i*‖x‖^2).trans (J_lower w i x))) hs)

/-- Contact. -/
theorem Form.contact (ha : Form A) {R c : ℝ} (hc : 0 < c)
    (hr : w.radius i ≤ R) (hl : c ≤ w.cosine i) :
    Lower (theta w i A) (R/(2*c)) := by
  intro x
  rw [theta_pair]
  have hp := w.radius_pos i
  have hR := hp.trans_le hr
  have he := mul_le_mul_of_nonneg_right (div_le_div₀
    (by have := w.cosine_pos i; positivity : 0 ≤ 2*w.cosine i)
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2)) hp hr) (sq_nonneg ‖x‖)
  have hs := (he.trans (J_lower w i x)).trans
    (le_add_of_nonneg_left (ha.pos (rho w i x)))
  rw [div_mul_eq_mul_div] at hs
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ hR).mp hs]

/-- Theta difference. -/
theorem theta_difference (A B : Op) : ‖theta w i A - theta w i B‖ ≤ ‖A-B‖ := by
  have hr : ‖rho w i‖ ≤ 1 := reflect_norm (w.normal_unit _)
  unfold theta
  rw [add_sub_add_right_eq_sub,← sub_mul,← mul_sub]
  have ht := (norm_mul_le (rho w i) (A-B)).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  exact (norm_mul_le _ _).trans ((mul_le_mul ht hr (norm_nonneg _) (by positivity)).trans_eq
    (by ring))

end Flows.Billiards3D.Section.Curvature
end

/- Restriction of the jump to the outgoing transverse plane. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} (w : Orbit T) (i : ℤ) {x : E3}

/-- Lift to the tangent plane along the outgoing velocity. -/
def ell (x : E3) := x - (⟪w.normal i,x⟫ / w.cosine i) • w.v i

/-- Ell tangent. -/
theorem ell_tangent (x : E3) : ⟪w.normal i,ell w i x⟫ = 0 := by
  rw [ell,inner_sub_right,real_inner_smul_right,real_inner_comm (w.v i) (w.normal i)]
  change ⟪w.normal i,x⟫ - ⟪w.normal i,x⟫/w.cosine i*w.cosine i = 0
  rw [div_mul_cancel₀ _ (w.cosine_pos i).ne',sub_self]

/-- Ell project. -/
theorem ell_project (hx : ⟪w.v i,x⟫ = 0) : transverse (w.v i) (ell w i x) = x := by
  unfold transverse ell
  rw [inner_sub_right,hx,real_inner_smul_right,real_inner_self_eq_norm_sq,w.v_unit,
    one_pow,mul_one,zero_sub,neg_smul]
  abel

/-- Ell sq. -/
theorem ell_sq (hx : ⟪w.v i,x⟫ = 0) :
    ‖ell w i x‖^2 = ‖x‖^2 + (⟪eta w i,x⟫ / w.cosine i)^2 := by
  unfold ell eta transverse
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (w.v i) x,hx,norm_smul,
    Real.norm_eq_abs,w.v_unit,mul_one,sq_abs,inner_sub_left,real_inner_smul_left,hx]
  ring

/-- Length of the tangent lift. -/
theorem ell_norm (hx : ⟪w.v i,x⟫ = 0) : ‖ell w i x‖ ≤ ‖x‖ / w.cosine i := by
  have hc := w.cosine_pos i
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (eta w i) x) 2
  rw [sq_abs,mul_pow,eta_norm_sq] at he
  rw [ell_sq w i hx,div_pow,div_pow]
  field_simp
  linarith only [he]

/-- The quadratic form of the collision term in curvstep. -/
theorem J_transverse (hx : ⟪w.v i,x⟫ = 0) :
    ⟪x,J w i x⟫ = (2*w.cosine i/w.radius i)*‖ell w i x‖^2 := by
  rw [J_pair,real_inner_self_eq_norm_sq,ell_sq w i hx]
  have hc := w.cosine_pos i
  have hr := w.radius_pos i
  field_simp

/-- Eta orthogonal. -/
theorem eta_orthogonal : ⟪w.v i,eta w i⟫ = 0 := by
  unfold eta transverse
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,w.v_unit]
  ring

/-- J velocity. -/
theorem J_velocity : J w i (w.v i) = (2*w.cosine i / w.radius i) • w.v i := by
  unfold J
  rw [add_apply,smul_apply,smul_apply,rank_apply,real_inner_comm (w.v i) (eta w i),eta_orthogonal,
    zero_smul,smul_zero,add_zero]
  rfl

end Flows.Billiards3D.Section.Curvature
end
