import Flows.Billiards3D.Visits.VisitImpact
import Flows.Billiards3D.Geometry.Source

/-! # VisitCompare -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
open Curvature
variable {T : Table} {w u : Orbit T} {i : ℤ} {δ s e D : ℝ}

/-- The two return times differ by at most twice the
straight flight error divided by the first trajectory's incidence cosine. -/
theorem time_gap (hb : w.ball i = u.ball i) (hf : w.Far i s)
    (h : 0 ≤ e) (hs : e < s) (hr : 2*e < w.radius (i+1)*w.cosine (i+1)^2)
    (he : ∀ t ∈ Icc 0 (u.length i), ‖u.line i t - w.line i t‖ ≤ e) :
    w.cosine (i+1)*|u.length i-w.length i| ≤ 2*e := by
  rcases le_total (w.length i) (u.length i) with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact late_hit ht hr he
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact (early_hit hb hf ht hs (he _ ⟨(u.length_pos _).le,le_rfl⟩)).2.trans (by linarith)

/-- Compare contacts by first comparing the positions at
the same time. -/
theorem contact_gap (hb : w.ball i = u.ball i) (hf : w.Far i s)
    (h : 0 ≤ e) (hs : e < s) (hr : 2*e < w.radius (i+1)*w.cosine (i+1)^2)
    (he : ∀ t ∈ Icc 0 (u.length i), ‖u.line i t - w.line i t‖ ≤ e) :
    w.cosine (i+1)*‖u.q (i+1)-w.q (i+1)‖ ≤ 3*e := by
  have ha := he _ ⟨(u.length_pos i).le,le_rfl⟩
  have ht := time_gap hb hf h hs hr he
  have hu : u.line i (u.length i) = u.q (i+1) := (u.flight i).symm
  rw [hu] at ha
  have hx : ‖w.line i (u.length i) - w.q (i+1)‖ = |u.length i-w.length i| := by
    rw [line,w.flight,add_sub_add_left_eq_sub,← sub_smul,norm_smul,w.v_unit,mul_one,
      Real.norm_eq_abs]
  rw [← sub_add_sub_cancel _ (w.line i (u.length i)) _]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ha hx.le)) (w.cosine_pos _).le).trans ?_
  rw [mul_add]
  linarith only [ht,mul_le_of_le_one_left h (w.cosine_le_one (i+1))]

/-- The normal at a shared ball depends on the position
with Lipschitz constant the reciprocal of the radius. -/
theorem normal_gap (ha : w.ball i = u.ball i) :
    ‖u.normal i - w.normal i‖ = (w.radius i)⁻¹ * ‖u.q i - w.q i‖ := by
  have hr : u.radius i = w.radius i := by rw [radius,radius,ha]
  rw [normal,normal,hr,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (w.radius_pos _)),radial,radial,ha,sub_sub_sub_cancel_right]

/-- Reflection preserves the incoming velocity difference
for a fixed normal. Moving the normal contributes a separate term. -/
theorem velocity_gap (ha : w.ball (i+1) = u.ball (i+1)) :
    ‖u.v (i+1)-w.v (i+1)‖ ≤ ‖u.v i-w.v i‖ +
      4 * (w.radius (i+1))⁻¹ * ‖u.q (i+1)-w.q (i+1)‖ := by
  rw [← rho_in u i,← rho_in w i,← sub_add_sub_cancel _ (rho u (i+1) (w.v i)) _]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← map_sub,rho,reflect_isometry (u.normal_unit _)]
  rw [← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [w.v_unit,mul_one,rho,rho,mul_assoc,← normal_gap ha]
  exact reflect_difference (u.normal_unit _) (w.normal_unit _)

end Flows.Billiards3D.Section.Orbit
