import Flows.Billiards3D.Landing.HeirPartitionTransfer

/-! # Relative density bounds on a disk -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {δ B : ℝ}

/-- Linear error for an exponential. -/
theorem exp_bound {b x : ℝ} (hb : 0 ≤ b) (hx : x ∈ Icc (0:ℝ) 1) :
    exp (b*x) ≤ 1 + exp b * b * x := by
  have hm := mul_le_of_le_one_right hb hx.2
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(b*x))) (exp_pos (b*x)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hm) (mul_nonneg hb hx.1)]

/-- Relative error constant. -/
def variation (P : Params) (B : ℝ) := exp P.c*P.c*(1+B)+B

/-- A one-sided density bound.
The forward Jacobian is at least one and has a uniform Lipschitz bound. -/
theorem upper (a : Centered P ℓ F h) (hp : P.IsStdPair ℓ)
    (hu : u ∈ domain F ℓ) (hv : v ∈ domain F ℓ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : ‖u-v‖ ≤ δ) (hB : 0 ≤ B) (hj : |area F ℓ u-area F ℓ v| ≤ B*‖u-v‖) :
    density F ℓ u / density F ℓ v ≤ 1 + variation P B * δ^P.γ := by
  have hγ := P.γ_pos
  have hc := P.c_pos
  have he : δ^P.γ ∈ Icc (0:ℝ) 1 := ⟨by positivity,rpow_le_one hd.le hd' hγ.le⟩
  have hδ : δ ≤ δ^P.γ := by
    simpa using rpow_le_rpow_of_exponent_ge hd hd' (show P.γ ≤ 1 by linarith [P.γ_lt])
  have ha : area F ℓ v / area F ℓ u ≤ 1 + B*δ^P.γ := by
    have hl := area_lower a hu
    rw [div_le_iff₀ (zero_lt_one.trans_le hl),add_mul,one_mul]
    have hw := le_mul_of_one_le_right (show 0 ≤ B*δ^P.γ by positivity) hl
    linarith only [hw,(abs_le.mp hj).1,mul_le_mul_of_nonneg_left (hg.trans hδ) hB]
  have hr : ℓ.ρ (inv F ℓ u) / ℓ.ρ (inv F ℓ v) ≤ 1 + exp P.c*P.c*δ^P.γ := by
    obtain ⟨hx,ex⟩ := inv_mem hu
    obtain ⟨hy,ey⟩ := inv_mem hv
    have hz := a.expand hy hx
    rw [ex,ey] at hz
    refine (((Params.isStdPair_iff.mp hp).2.2.2.1 _ hx _ hy).trans ?_).trans (exp_bound hc.le he)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hz.trans hg) hγ.le) hc.le)
  unfold density
  rw [div_div_div_comm,div_div_eq_mul_div,mul_div_assoc]
  have hb := mul_nonneg (exp_pos P.c).le hc.le
  have ht := mul_le_of_le_one_right hB he.2
  refine (mul_le_mul hr ha (div_nonneg (zero_le_one.trans (area_lower a hv))
    (zero_le_one.trans (area_lower a hu))) (by positivity)).trans ?_
  unfold variation
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hb he.1)]

/-- Two-sided relative density estimate. -/
theorem relative (a : Centered P ℓ F h) (hp : P.IsStdPair ℓ)
    (hu : u ∈ domain F ℓ) (hv : v ∈ domain F ℓ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : ‖u-v‖ ≤ δ) (hB : 0 ≤ B) (hj : |area F ℓ u-area F ℓ v| ≤ B*‖u-v‖) :
    |density F ℓ u / density F ℓ v - 1| ≤ variation P B * δ^P.γ := by
  have h₁ := upper a hp hu hv hd hd' hg hB hj
  have h₂ := upper a hp hv hu hd hd' (by rwa [norm_sub_rev]) hB
    (by rwa [abs_sub_comm,norm_sub_rev])
  have hp₁ := pos a hp hu
  have hp₂ := pos a hp hv
  rw [div_le_iff₀ hp₁] at h₂
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hp₂]
  constructor
  · by_cases he : density F ℓ v ≤ density F ℓ u
    · have hc := P.c_pos
      have hn : 0 ≤ variation P B * δ^P.γ := by unfold variation; positivity
      linarith only [he,mul_nonneg hn hp₂.le]
    have hc := P.c_pos
    have hn : 0 ≤ variation P B * δ^P.γ := by unfold variation; positivity
    linarith only [h₂,mul_le_mul_of_nonneg_left (le_of_not_ge he) hn]
  linarith only [h₁]

end Flows.Billiards3D.Front.Rotation.Partition
