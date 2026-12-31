import Flows.Billiards3D.Rotation.SweepRaw

/-! # Incoming weights in tilt coordinates -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}

/-- Support and variation of the plane, tilt and time weight. -/
structure IncomingWeight (z : E2) (δ e B : ℝ) (k : E2 → E2 → ℝ → ℝ) : Prop where
  pos : 0 < B
  radius : δ ≤ 1/4
  tilt : e ≤ 1/4
  bound : ∀ u a s, k u a s ∈ Icc 0 B
  support : ∀ u a s, k u a s ≠ 0 → u ∈ ball z δ ∧ ‖a‖ ≤ e ∧ |s| ≤ δ
  gap : ∀ u a s u' a' s', k u a s-k u' a' s' ≤ B*(‖u-u'‖+‖a-a'‖+|s-s'|)

/-- Tilt and time shift at a fixed foot. -/
def shifted (τ : E2 → ℝ) (g : E2 → E2) (z : E2) (k : E2 → E2 → ℝ → ℝ)
    (u v : E2) (s : ℝ) :=
  k u (v-g u) (-time τ z (v-g u) u-s)

/-- Size of the signed time on the support. -/
theorem shifted_support (hk : IncomingWeight z δ e B k)
    (hr : Regular (ball z δ) τ g L) (ht : ∀ u ∈ ball z δ, |τ u| ≤ A)
    (h : shifted τ g z k u v s ≠ 0) : v ∈ region ∧ |s| ≤ A+1 := by
  obtain ⟨hu,ha,hs⟩ := hk.support _ _ _ h
  have hp : ‖u-z‖ ≤ 1/4 := (show ‖u-z‖ < δ by simpa [mem_ball,dist_eq_norm] using hu).le.trans hk.radius
  have hm := (abs_real_inner_le_norm (v-g u) (u-z)).trans
    (mul_le_mul (ha.trans hk.tilt) hp (norm_nonneg _) (by norm_num))
  have hv := inside (hr.small _ hu) (ha.trans hk.tilt)
  rw [slope,add_sub_cancel] at hv
  refine ⟨hv,?_⟩
  unfold time at hs
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp hs,abs_le.mp hm,abs_le.mp (ht u hu),hk.radius])

/-- Arrival times at different tilts. -/
theorem time_gap (hr : Regular (ball z δ) τ g L) (hd : δ ≤ 1/4)
    (hu : u ∈ ball z δ) (hu' : u' ∈ ball z δ) (ha : ‖a‖ ≤ 1/4) (a' : E2) :
    |time τ z a u-time τ z a' u'| ≤ ‖u-u'‖+‖a-a'‖ := by
  have hτ : ‖τ u-τ u'‖ ≤ (1/2)*‖u-u'‖ := by
    apply hr.convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hr.grad x hx).differentiableAt) _ hu' hu
    intro x hx
    rw [(hr.grad x hx).fderiv,innerSL_apply_norm]
    exact hr.small _ hx
  have hp : ‖u'-z‖ ≤ 1/4 := (show ‖u'-z‖ < δ by simpa [mem_ball,dist_eq_norm] using hu').le.trans hd
  have he : time τ z a u-time τ z a' u' =
      τ u-τ u'+⟪a,u-u'⟫+⟪a-a',u'-z⟫ := by
    simp only [time,inner_sub_right,inner_sub_left]; ring
  rw [he]
  rw [Real.norm_eq_abs] at hτ
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [hτ,(abs_real_inner_le_norm a (u-u')).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)),
    (abs_real_inner_le_norm (a-a') (u'-z)).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)),
    norm_nonneg (a-a'),norm_nonneg (u-u')]

end Flows.Billiards3D.Front.Rotation
