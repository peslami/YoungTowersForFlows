import Flows.Billiards3D.Landing.HeirPartitionDensity

/-! # A signed weight times the planar density -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {δ B N : ℝ} {f : E3 × E3 → ℝ} {z x : E2}

/-- Distance on the original front.
A point of the disk is close to the state at its center. -/
theorem phase_gap (a : Centered P ℓ F h) (hz : z ∈ domain F ℓ)
    (hx : x ∈ ℓ.D) (hw : project F ℓ x ∈ ball z δ) :
    dist (ℓ.phase (inv F ℓ z)) (ℓ.phase x) ≤ (1+P.b⁻¹)*δ := by
  obtain ⟨hy,he⟩ := inv_mem hz
  have h₁ := a.expand hx hy
  rw [he,← dist_eq_norm z,dist_comm z] at h₁
  have ht := h₁.trans (mem_ball.mp hw).le
  have hv := (Table.norm_vel_sub_le_inv P.a_pos.le a.graph hy hx).trans
    (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr P.b_pos.le))
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,add_mul,one_mul,max_le_iff]
  exact ⟨ht.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hv)),
    hv.trans (le_add_of_nonneg_left ((norm_nonneg _).trans ht))⟩

/-- Cost of replacing a weighted density at the center. -/
def cost (P : Params) (B N : ℝ) :=
  N*variation P B + N*(1+P.b⁻¹)^P.γ

/-- Weighted density at a center. -/
def value (F : Plane) (ℓ : StdPair) (f : E3 × E3 → ℝ) (z : E2) :=
  f (ℓ.phase (inv F ℓ z)) * density F ℓ z

/-- Replacement on a selected disk. -/
theorem freeze (a : Centered P ℓ F h) (hp : P.IsStdPair ℓ)
    (hf : HolderControl (fun y : ℓ.leaf => f y) P.γ N)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hb : ball z δ ⊆ domain F ℓ)
    (hx : x ∈ ℓ.D) (hw : project F ℓ x ∈ ball z δ) (hB : 0 ≤ B)
    (hj : ∀ u ∈ ball z δ, ∀ v ∈ ball z δ, |area F ℓ u-area F ℓ v| ≤ B*‖u-v‖) :
    |value F ℓ f z / density F ℓ (project F ℓ x) - f (ℓ.phase x)| ≤
      cost P B N * δ^P.γ := by
  have hz := mem_ball_self (x := z) hd
  have hr := relative a hp (hb hz) (hb hw) hd hd'
    (by rw [← dist_eq_norm,dist_comm]; exact (mem_ball.mp hw).le) hB (hj _ hz _ hw)
  let p : ℓ.leaf := ⟨ℓ.phase (inv F ℓ z),mem_image_of_mem _ (inv_mem (hb hz)).1⟩
  let q : ℓ.leaf := ⟨ℓ.phase x,mem_image_of_mem _ hx⟩
  have he : dist p q ≤ (1+P.b⁻¹)*δ := phase_gap a (hb hz) hx hw
  have hg := (hf.variation p q).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow dist_nonneg he P.γ_pos.le) hf.nonneg)
  have ht := P.b_pos
  rw [Real.norm_eq_abs,Real.mul_rpow (by positivity) hd.le] at hg
  have hh : |f p| ≤ N := by simpa using hf.bound p
  rw [value,mul_div_assoc,cost,add_mul]
  refine (abs_sub_le _ (f p) _).trans (add_le_add ?_ (hg.trans_eq (mul_assoc _ _ _).symm))
  change |f p * _ - f p| ≤ _
  rw [← mul_sub_one,abs_mul,mul_assoc]
  exact mul_le_mul hh hr (abs_nonneg _) hf.nonneg

end Flows.Billiards3D.Front.Rotation.Partition
