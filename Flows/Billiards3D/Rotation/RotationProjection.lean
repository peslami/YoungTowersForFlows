import Flows.Billiards3D.Rotation.RotationCone

/-! # Comparison of endpoint projections and displacements -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {h ε U : ℝ}

/-- Small. -/
def small (U h ε : ℝ) := 0 ≤ ε ∧ ε ≤ 1/4 ∧ (16+16*U)*ε ≤ h

/-- Projection gain. -/
theorem projection_gain (hs : small U h ε) (hU : 0 ≤ U)
    {t f w r s : ℝ} (ht : |t| ≤ U) (hf : |f| ≤ ε) (hw : |w| ≤ ε*r^2)
    (hr : 0 ≤ r) (hs' : 0 ≤ s) (hd : |s-r| ≤ ε*r) :
    w + (t-h+f)*s^2/2 ≤ t*r^2/2 ∧ s ≤ 5/4*r := by
  obtain ⟨h0,h1,h2⟩ := hs
  have hh : 0 ≤ h := by nlinarith
  have h3 : r/2 ≤ s := by nlinarith [(abs_le.mp hd).1]
  have h4 : s ≤ 5/4*r := by nlinarith [(abs_le.mp hd).2]
  have hb : |s^2-r^2| ≤ 3*ε*r^2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hs' hr)]
    exact (mul_le_mul (by linarith : s+r ≤ 3*r) hd (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))
  have hc : (h-f)*s^2 ≥ (h-ε)*(r/2)^2 := by
    have he : 0 ≤ h-ε := by nlinarith
    exact mul_le_mul (sub_le_sub_left (abs_le.mp hf).2 h)
      (pow_le_pow_left₀ (by positivity) h3 2) (sq_nonneg _) (he.trans (sub_le_sub_left (abs_le.mp hf).2 h))
  have h5 := (le_abs_self (t*(s^2-r^2))).trans
    ((abs_mul _ _).le.trans (mul_le_mul ht hb (abs_nonneg _) hU))
  refine ⟨?_,h4⟩
  linarith only [hc,h5,(abs_le.mp hw).2,mul_le_mul_of_nonneg_right h2 (sq_nonneg r),
    mul_nonneg h0 (sq_nonneg r),mul_nonneg (mul_nonneg hU h0) (sq_nonneg r)]

/-- Projection identity. -/
theorem projection_identity (F : Plane) {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (u v : E2) (a b : ℝ) :
    ⟪(F.Q v-b • q)-(F.Q u-a • p),p⟫ =
      ⟪dir F p,v-u⟫-(b-a)+b*‖q-p‖^2/2 := by
  rw [Plane.Q,Plane.Q,sub_sub_sub_comm,add_sub_add_left_eq_sub,← map_sub,inner_sub_left,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hp,norm_sub_sq_real,hq,hp,dir,ContinuousLinearMap.adjoint_inner_left]
  change ⟪F.E (v-u),p⟫-_ = ⟪p,F.E (v-u)⟫- _ + _
  rw [real_inner_comm p (F.E (v-u))]
  ring

/-- Displacement error. -/
theorem displacement_error {p q P' Q' : E3} {a b f g : ℝ}
    (hU : 0 ≤ U) (hs : small U h ε) (hb : |b| ≤ U) (hg : |g| ≤ ε)
    (hm : |g-f|+|b-a| * ‖P'-p‖ ≤ ε*‖q-p‖)
    (he : ‖(Q'-P')-(q-p)‖ ≤ ε*‖q-p‖) (hp : ‖P'‖ = 1)
    (hv : ‖Q'-P'‖ ≤ 5/4*‖q-p‖) :
    ‖(b • q-(b-h+g) • Q')-(a • p-(a-h+f) • P')‖ ≤ 3/2*h*‖q-p‖ := by
  obtain ⟨h0,_,h2⟩ := hs
  have hh : 0 ≤ h := by nlinarith
  rw [show (b • q-(b-h+g) • Q')-(a • p-(a-h+f) • P') =
    (h-g) • (Q'-P') - b • ((Q'-P')-(q-p)) - ((g-f) • P' + (b-a) • (P'-p)) by module]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _)) ?_)
  simp only [norm_smul,Real.norm_eq_abs,hp,mul_one]
  have h3 := abs_sub h g
  rw [abs_of_nonneg hh] at h3
  have hb' := mul_le_mul hb he (norm_nonneg _) hU
  have h4 := mul_le_mul (h3.trans (add_le_add le_rfl hg)) hv (norm_nonneg _) (add_nonneg hh h0)
  linarith only [h4,hb',hm,mul_le_mul_of_nonneg_right h2 (norm_nonneg (q-p)),
    mul_nonneg h0 (norm_nonneg (q-p)),mul_nonneg (mul_nonneg hU h0) (norm_nonneg (q-p))]

end Flows.Billiards3D.Front.Rotation
