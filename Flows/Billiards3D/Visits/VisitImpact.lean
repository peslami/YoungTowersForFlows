import Flows.Billiards3D.Exchange.Margin
import Flows.Billiards3D.Exchange.Canonical

/-! # VisitImpact -/

open Billiard3D Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {w u : Orbit T} {i : ℤ} {t s e D : ℝ}

/-- Position along the straight line before reflection,
with the time measured from collision i. -/
def line (w : Orbit T) (i : ℤ) (t : ℝ) := w.q i + t • w.v i

/-- Bound the distance of two straight flights at the same
time by the initial position and velocity differences. -/
theorem line_error (ht : 0 ≤ t) (hd : t ≤ D)
    (he : ‖u.q i - w.q i‖ + D*‖u.v i - w.v i‖ ≤ e) :
    ‖u.line i t - w.line i t‖ ≤ e := by
  rw [line,line,add_sub_add_comm,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (norm_nonneg _))).trans he

/-- The distance to the terminal obstacle grows at least
linearly at the incoming cosine rate before impact. -/
theorem approach (w : Orbit T) (i : ℤ) (t : ℝ) :
    w.radius (i+1) + w.cosine (i+1)*(w.length i-t) ≤
      ‖w.line i t - T.ctr (w.ball (i+1)).1 (w.ball (i+1)).2‖ := by
  have he : w.line i t - T.ctr (w.ball (i+1)).1 (w.ball (i+1)).2 =
      w.radial (i+1) - (w.length i-t) • w.v i := by
    rw [line,radial,w.flight,sub_smul]
    abel
  rw [he]
  have hn : ⟪w.radial (i+1),w.normal (i+1)⟫ = w.radius (i+1) := by
    rw [normal,real_inner_smul_right,real_inner_self_eq_norm_sq,w.radial_norm]
    have hp := w.radius_pos (i+1)
    field_simp

  have h := (le_abs_self _).trans (abs_real_inner_le_norm
    (w.radial (i+1) - (w.length i-t) • w.v i) (w.normal (i+1)))
  rw [inner_sub_left,real_inner_smul_left,hn,w.incoming_cosine,w.normal_unit,mul_one] at h
  linarith only [h]

/-- A short continuation beyond impact goes inside the
terminal ball by at least half the linear prediction. -/
theorem penetrate (w : Orbit T) (i : ℤ) {d : ℝ} (hd : 0 ≤ d)
    (hb : d ≤ w.radius (i+1)*w.cosine (i+1)) :
    ‖w.line i (w.length i+d) - T.ctr (w.ball (i+1)).1 (w.ball (i+1)).2‖ +
      w.cosine (i+1)*d/2 ≤ w.radius (i+1) := by
  have he : w.line i (w.length i+d) - T.ctr (w.ball (i+1)).1 (w.ball (i+1)).2 =
      w.radial (i+1) + d • w.v i := by
    rw [line,radial,w.flight,add_smul]
    abel
  rw [he]
  have hp := w.radius_pos (i+1)
  have hn : ⟪w.radial (i+1),w.v i⟫ = -w.cosine (i+1)*w.radius (i+1) := by
    have h := w.incoming_cosine i
    rw [normal,real_inner_smul_right,real_inner_comm,← div_eq_inv_mul,div_eq_iff hp.ne'] at h
    exact h
  have h := norm_add_sq_real (w.radial (i+1)) (d • w.v i)
  rw [real_inner_smul_right,hn,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,w.v_unit,
    mul_one,w.radial_norm] at h
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h,mul_le_mul_of_nonneg_right hb hd,
    sq_nonneg (w.radius (i+1)-‖w.radial (i+1)+d • w.v i‖)]

/-- A flight stays outside every sphere up to and including
its endpoint. -/
theorem exterior (w : Orbit T) (i : ℤ) (ht : t ∈ Icc 0 (w.length i))
    (a : Fin T.k × (Fin 3 → ℤ)) :
    T.radius a.1 ≤ ‖w.line i t - T.ctr a.1 a.2‖ := by
  rcases ht.2.eq_or_lt with rfl|hl
  · rw [line,← w.flight]
    exact Table.mem_config_iff.mp (Table.M_subset_Omega
      (Table.MPos_subset_M (w.outgoing (i+1)))).1 _ _
  have hm := Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing i))
  exact Table.mem_config_iff.mp (Table.flow0_mem_Omega hm ht.1
    (fun hx => hl.not_ge hx.2)).1 _ _

/-- If the second collision is earlier, the positive
clearance excludes a different terminal ball. -/
theorem early_hit (hb : w.ball i = u.ball i) (hf : w.Far i s)
    (ht : u.length i ≤ w.length i) (hs : e < s)
    (he : ‖u.line i (u.length i) - w.line i (u.length i)‖ ≤ e) :
    w.ball (i+1) = u.ball (i+1) ∧
      w.cosine (i+1)*(w.length i-u.length i) ≤ e := by
  let a := u.ball (i+1)
  have h : ‖w.line i (u.length i) - T.ctr a.1 a.2‖ ≤ T.radius a.1 + e := by
    rw [← sub_add_sub_cancel _ (u.line i (u.length i)) (T.ctr a.1 a.2)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (w.line _ _),show u.line i (u.length i) = u.q (i+1) from (u.flight i).symm]
    rw [show u.line i (u.length i) = u.q (i+1) from (u.flight i).symm] at he
    rw [add_comm]
    exact add_le_add (u.radial_norm _).le he
  have hball : w.ball (i+1) = a := by
    by_contra hne
    have hd : a ≠ w.ball i := by rw [hb]; exact (Polygon.distinct u i).symm
    have hx := hf a hd (Ne.symm hne) _ ⟨(u.length_pos i).le,ht⟩
    exact hs.not_ge (le_of_add_le_add_left (hx.trans h))
  refine ⟨hball,?_⟩
  have hp := w.approach i (u.length i)
  rw [← hball] at h
  exact le_of_add_le_add_left (hp.trans h)

/-- At a later impact the straight continuation cannot
penetrate more than the position error of the two lines. -/
theorem late_hit (ht : w.length i ≤ u.length i)
    (hs : 2*e < w.radius (i+1)*w.cosine (i+1)^2)
    (he : ∀ t ∈ Icc 0 (u.length i), ‖u.line i t - w.line i t‖ ≤ e) :
    w.cosine (i+1)*(u.length i-w.length i) ≤ 2*e := by
  let d := min (u.length i - w.length i) (w.radius (i+1)*w.cosine (i+1))
  have hd : 0 ≤ d := le_min (sub_nonneg.mpr ht)
    (mul_pos (w.radius_pos _) (w.cosine_pos _)).le
  have hb := w.penetrate i hd (min_le_right _ _)
  have hle : d ≤ u.length i - w.length i := min_le_left _ _
  have hx : w.length i + d ∈ Icc 0 (u.length i) :=
    ⟨add_nonneg (w.length_pos _).le hd,by linarith⟩

  have hl := u.exterior i hx (w.ball (i+1))
  rw [← sub_add_sub_cancel _ (w.line i (w.length i+d)) _] at hl
  have h' := hl.trans ((norm_add_le _ _).trans (add_le_add (he _ hx) le_rfl))
  change w.radius (i+1) ≤ _ at h'
  have hh : w.cosine (i+1)*d ≤ 2*e := by linarith only [hb,h']
  unfold d at hh
  rcases min_choice (u.length i - w.length i) (w.radius (i+1)*w.cosine (i+1)) with h|h
  · rwa [h] at hh
  rw [h] at hh
  linarith only [hh,hs]

end Flows.Billiards3D.Section.Orbit
