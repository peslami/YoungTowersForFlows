import Flows.Billiards3D.Rotation.SweepIntegral

/-! # Small diameter of the physical lift -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}


local notation "X" => E3 × E3
variable (F : Plane)


local notation "Λ" => Measure.prod (volume : Measure E3) area


/-- Uniform distance to the central state. -/
theorem central (hr : Regular (ball z δ) τ g L) (ht : ∀ u ∈ ball z δ, |τ u| ≤ A)
    (hd : δ ≤ 1/4) (hu : u ∈ ball z δ) (ha : ‖a‖ ≤ e) (he : e ≤ 1/4) (hs : |s| ≤ δ) :
    dist (front F τ g z a u-s • velocity F g a u,velocity F g a u)
      (front F τ g z 0 z,velocity F g 0 z) ≤
        3*δ+e+(1+A)*(3*(L*δ+e)) := by
  have hz : z ∈ ball z δ := mem_ball_self (lt_of_le_of_lt dist_nonneg (mem_ball.mp hu))
  have hu' : ‖u-z‖ ≤ δ := by simpa [dist_eq_norm] using (mem_ball.mp hu).le
  have hg := hr.gap hu hz
  have hl : 0 ≤ L := (norm_nonneg _).trans (hr.bound _ hu)
  have h₁ := unit F (inside (hr.small _ hu) (ha.trans he))
  have h₂ := unit F (inside (a := 0) (hr.small _ hz) (by norm_num))
  let p := velocity F g a u
  let q := velocity F g 0 z
  have hp : ‖p‖ = 1 := h₁.1
  have hv : ‖p-q‖ ≤ 3*(L*δ+e) := by
    refine (direction_inverse F h₁.1 h₂.1 h₁.2 h₂.2).trans ?_
    rw [project_lift,project_lift,slope,slope,add_zero,add_sub_right_comm]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hg.trans (mul_le_mul_of_nonneg_left hu' hl)) ha)) (by norm_num)
  have hc := time_gap hr hd hu hz (ha.trans he) 0
  rw [sub_zero] at hc
  have ht' : time τ z 0 z = τ z := by simp [time]
  rw [ht'] at hc
  have hA : 0 ≤ A := (abs_nonneg _).trans (ht _ hz)
  have he' : 0 ≤ e := (norm_nonneg _).trans ha
  have hd' : 0 ≤ δ := (abs_nonneg _).trans hs
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  refine max_le ?_ (hv.trans (by nlinarith [mul_nonneg hA (show 0 ≤ 3*(L*δ+e) by positivity)]))
  change ‖F.Q u-time τ z a u • p-s • p-(F.Q z-time τ z 0 z • q)‖ ≤ _
  rw [ht',show F.Q u-time τ z a u • p-s • p-(F.Q z-τ z • q) =
    F.E (u-z)-(time τ z a u-τ z) • p-s • p-τ z • (p-q) by
      rw [map_sub]; unfold Plane.Q; module]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  simp only [F.E.norm_map,norm_smul,Real.norm_eq_abs,hp,mul_one]
  linarith only [hu',hs,hc,ha,mul_le_mul (ht _ hz) hv (norm_nonneg _) hA,
    (norm_nonneg _).trans hv]

/-- At most one active lift for sufficiently small scales. -/
theorem small_support (hk : IncomingWeight z δ e B k)
    (hr : Regular (ball z δ) τ g L) (ht : ∀ u ∈ ball z δ, |τ u| ≤ A)
    (hd : 3*δ+e+(1+A)*(3*(L*δ+e)) < 1/2) (x y : X)
    (hx : raw F (shifted τ g z k) x ≠ 0) (hy : raw F (shifted τ g z k) y ≠ 0) :
    dist x y < 1 := by
  obtain ⟨u,hu,a,ha,s,hs,rfl⟩ := recover_state F hk hx
  obtain ⟨v,hv,b,hb,t,ht',rfl⟩ := recover_state F hk hy
  exact (dist_triangle_right _ _ (front F τ g z 0 z,velocity F g 0 z)).trans_lt
    (by linarith only [central F hr ht hk.radius hu ha hk.tilt hs,
      central F hr ht hk.radius hv hb hk.tilt ht',hd])

end Flows.Billiards3D.Front.Rotation
