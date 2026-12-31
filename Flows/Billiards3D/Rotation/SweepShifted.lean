import Flows.Billiards3D.Rotation.SweepIncoming

/-! # Uniform bounds for the shifted weight -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}

/-- Variation of the shifted weight inside and outside the disk. -/
theorem shifted_gap (hk : IncomingWeight z δ e B k) (hl : 0 ≤ L)
    (hr : Regular (ball z δ) τ g L) (u v : E2) (s : ℝ) (u' v' : E2) (s' : ℝ) :
    shifted τ g z k u v s-shifted τ g z k u' v' s' ≤
      (2*(1+L)*B)*(‖u-u'‖+‖v-v'‖+|s-s'|) := by
  have hb := hk.pos
  by_cases hx : shifted τ g z k u v s = 0
  · rw [hx]
    exact (sub_nonpos.mpr (hk.bound _ _ _).1).trans (by positivity)
  obtain ⟨hu,ha,_⟩ := hk.support _ _ _ hx
  rw [mul_comm _ B,mul_assoc]
  by_cases hy : u' ∈ ball z δ
  · refine (hk.gap _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    have hd : ‖v-g u-(v'-g u')‖ ≤ ‖v-v'‖+L*‖u-u'‖ := by
      rw [show v-g u-(v'-g u') = v-v'-(g u-g u') by abel]
      exact (norm_sub_le _ _).trans (add_le_add_right (hr.gap hu hy) _)
    have ht := time_gap hr hk.radius hu hy (ha.trans hk.tilt) (v'-g u')
    have he (x y : ℝ) : |-x-s-(-y-s')| ≤ |x-y|+|s-s'| := by
      rw [show -x-s-(-y-s') = -((x-y)+(s-s')) by ring,abs_neg]
      exact abs_add_le _ _
    linarith only [ht,hd,he (time τ z (v-g u) u) (time τ z (v'-g u') u'),
      abs_nonneg (s-s'),mul_nonneg hl (norm_nonneg (v-v')),mul_nonneg hl (abs_nonneg (s-s'))]
  · have hz (a t) : k u' a t = 0 := by
      by_contra hn
      exact hy (hk.support _ _ _ hn).1
    unfold shifted
    rw [hz]
    have H := hk.gap u (v-g u) (-time τ z (v-g u) u-s) u' (v-g u) (-time τ z (v-g u) u-s)
    rw [hz,sub_self,sub_self,norm_zero,abs_zero,add_zero,add_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (norm_nonneg (v-v'))).trans
        ((le_add_of_nonneg_right (abs_nonneg (s-s'))).trans
          (le_mul_of_one_le_left (by positivity) (by linarith)))) hb.le)

/-- The tube weight with uniform constants. -/
theorem shifted_weight (hk : IncomingWeight z δ e B k) (hl : 0 ≤ L) (ha : 0 ≤ A)
    (hr : Regular (ball z δ) τ g L) (ht : ∀ u ∈ ball z δ, |τ u| ≤ A) :
    TubeWeight (shifted τ g z k) (A+1) (2*(1+L)*B) := by
  have hb := hk.pos
  refine ⟨by positivity,by positivity,fun u v s => ⟨(hk.bound _ _ _).1,
    (hk.bound _ _ _).2.trans (le_mul_of_one_le_left hb.le (by linarith))⟩,
    fun _ _ _ h => shifted_support hk hr ht h,shifted_gap hk hl hr⟩

end Flows.Billiards3D.Front.Rotation
