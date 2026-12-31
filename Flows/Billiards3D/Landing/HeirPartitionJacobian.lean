import Flows.Billiards3D.Landing.HeirPartitionProjection

/-! # Relative area distortion on a disk -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {D : Set E2}

/-- Forward area in plane coordinates. -/
def area (F : Plane) (ℓ : StdPair) (u : E2) := jac (project F ℓ) (inv F ℓ u)

variable (a : Centered P ℓ F h)
include a

/-- Projection increases area. -/
theorem area_lower (hu : u ∈ domain F ℓ) : 1 ≤ area F ℓ u := by
  have hx := (inv_mem hu).1
  unfold area
  rw [show (1:ℝ) = (1:ℝ)⁻¹^2 by simp]
  apply det_lower ((a.smooth hx).2.differentiableAt one_ne_zero) zero_lt_one
  filter_upwards [a.graph.isOpen.eventually_mem hx] with y hy
  rw [one_mul]
  exact (ℓ.norm_sub_le_norm_pos_sub _ _).trans (a.expand hx hy)

/-- Compact range of the projection parameters. -/
theorem in_box (hu : u ∈ domain F ℓ) (w : E2) (hw : ‖w‖ = 1) :
    data F ℓ (inv F ℓ u) w ∈ box P h := by
  refine ⟨⟨?_,?_,?_,(a.jet_mem hu).1⟩,(a.angle (inv_mem hu).1).1⟩
  all_goals simp [data,F.unit,ℓ.norm_vel,hw]

/-- Distance of projected velocities. -/
theorem ray_gap (hu : u ∈ domain F ℓ) (hv : v ∈ domain F ℓ) :
    ‖ray F ℓ u-ray F ℓ v‖ ≤ P.b⁻¹*‖u-v‖ := by
  obtain ⟨hx,ex⟩ := inv_mem hu
  obtain ⟨hy,ey⟩ := inv_mem hv
  have he := a.expand hy hx
  rw [ex,ey] at he
  exact (Table.norm_vel_sub_le_inv P.a_pos.le a.graph hx hy).trans
    (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr P.b_pos.le))

/-- Distance of the projection parameters. -/
theorem data_gap (hs : Convex ℝ D) (hd : D ⊆ domain F ℓ)
    (hl : Lip K ℓ) (hk : 0 ≤ K) (hu : u ∈ D) (hv : v ∈ D) (w : E2) :
    ‖data F ℓ (inv F ℓ u) w-data F ℓ (inv F ℓ v) w‖ ≤
      max P.b⁻¹ (1+K)*‖u-v‖ := by
  change ‖(ℓ.rot (inclE w),F.N,ray F ℓ u,jet F ℓ u) -
    (ℓ.rot (inclE w),F.N,ray F ℓ v,jet F ℓ v)‖ ≤ _
  have hb := mul_le_mul_of_nonneg_right (le_max_left P.b⁻¹ (1+K)) (norm_nonneg (u-v))
  have hr := (ray_gap a (hd hu) (hd hv)).trans hb
  have hj := (a.jet_gap hs hd hl hk hu hv).trans
    (mul_le_mul_of_nonneg_right (le_max_right P.b⁻¹ (1+K)) (norm_nonneg _))
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_le_iff]
  rw [Prod.norm_def,max_le_iff] at hj
  exact ⟨(norm_nonneg _).trans hr,(norm_nonneg _).trans hr,hr,hj⟩

omit a in
/-- Uniform area distortion.
The constant precedes the choice of heir and disk. -/
theorem area_control (P : Params) (h : ℝ) (hk : 0 ≤ K) :
    ∃ C > 0, ∀ (ℓ : StdPair) (F : Plane), Centered P ℓ F h → Lip K ℓ →
      ∀ D ⊆ domain F ℓ, Convex ℝ D → ∀ u ∈ D, ∀ v ∈ D,
        |area F ℓ u-area F ℓ v| ≤ C*‖u-v‖ := by
  obtain ⟨B,hB,h₁,h₂⟩ := bounds P h
  have hb := P.b_pos
  refine ⟨4*B*(B*max P.b⁻¹ (1+K)),by positivity,?_⟩
  intro ℓ F ha hl D hd hs u hu v hv
  have he (x) (hx : x ∈ D) (w : E2) (hw : ‖w‖ = 1) :
      ‖fderiv ℝ (project F ℓ) (inv F ℓ x) w‖ ≤ B := by
    rw [← F.E.norm_map,projected ha (inv_mem (hd hx)).1]
    exact h₁ _ (in_box ha (hd hx) w hw)
  rw [mul_assoc (4*B),mul_assoc B]
  refine (det_bounds (he u hu) (he v hv) ?_).2
  intro w hw
  rw [← F.E.norm_map,map_sub,projected ha (inv_mem (hd hu)).1,projected ha (inv_mem (hd hv)).1]
  exact (h₂ _ (in_box ha (hd hu) w hw) _ (in_box ha (hd hv) w hw)).trans
    (mul_le_mul_of_nonneg_left (data_gap ha hs hd hl hk hu hv w) hB.le)

end Flows.Billiards3D.Front.Rotation.Partition
