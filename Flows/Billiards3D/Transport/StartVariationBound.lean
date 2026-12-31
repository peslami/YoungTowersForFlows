import Flows.Billiards3D.Transport.StartDisk

/-! # Variation of the signed clock correction -/

open Billiard3D MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}




local notation "I" => Icc (0:ℝ) 1
variable {D : Set E2} {R : Set ℝ} {m : E2 → ℝ} {f b : E2 → ℝ → ℝ → ℝ}


local notation "Y" => (E2 × ℝ) × ℝ



open Flows.Framework
variable {δ e C : ℝ}

/-- Integral of the absolute clock derivative. -/
theorem clock_bound (hd : 0 < δ) (hk : HolderControl κ 1 (C/δ^2))
    (hs : ∀ s, κ s ≠ 0 → |s| ≤ δ) :
    (∫ s, |deriv κ s|) ≤ 2*C/δ := by
  have ht : tsupport κ ⊆ Icc (-δ) δ :=
    closure_minimal (fun s h => abs_le.mp (hs s h)) isClosed_Icc
  have hl : LipschitzWith ⟨C/δ^2,hk.nonneg⟩ κ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (κ x) (κ y) ≤ C/δ^2 * dist x y
    simpa only [dist_eq_norm,Real.rpow_one] using hk.variation x y
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-δ) δ)
    (f := fun s => |deriv κ s|) (fun s h => by
      rw [image_eq_zero_of_notMem_tsupport
        (show s ∉ tsupport (deriv κ) from fun H => h (ht (tsupport_deriv_subset H))),abs_zero])]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C/δ^2) measure_Icc_lt_top
    (fun s _ => by rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hl)).trans ?_
  rw [Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  exact le_of_eq (by field_simp; ring)

/-- Pointwise size of the signed coefficient. -/
theorem coefficient_bound (hu : ‖u-z‖ ≤ δ) (ha : ‖a‖ ≤ e) :
    |-⟪a,u-z⟫| ≤ δ*e := by
  rw [abs_neg,mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Integrated absolute density of the correction.
This bound remains valid under every measurable image. -/
theorem correction_variation (hd : 0 < δ) (ha : ‖a‖ ≤ e)
    (hm : UnitWeight m) (hu : ∀ u, m u ≠ 0 → u ∈ ball z δ)
    (hk : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ)
    (hb : HolderControl κ 1 (C/δ^2)) (hs : ∀ s, κ s ≠ 0 → |s| ≤ δ) :
    (∫ s, ∫ u, |m u * ((-⟪a,u-z⟫) * deriv κ s)|) ≤ 2*C*e := by
  have he : 0 ≤ e := (norm_nonneg _).trans ha
  have hi : Integrable m := Integrable.of_integral_ne_zero (by rw [hm.total]; norm_num)
  have hj : Integrable (fun s => |deriv κ s|) :=
    ((hk.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).abs
  have h (s : ℝ) : ‖∫ u, |m u * ((-⟪a,u-z⟫) * deriv κ s)|‖ ≤ δ*e*|deriv κ s| := by
    refine (norm_integral_le_of_norm_le (hi.mul_const (δ*e*|deriv κ s|)) ?_).trans ?_
    · filter_upwards with u
      rw [Real.norm_eq_abs,abs_abs,abs_mul,abs_of_nonneg (hm.nonneg u),abs_mul]
      by_cases hx : m u = 0
      · simp [hx]
      have hy : ‖u-z‖ ≤ δ := by simpa [dist_eq_norm] using (mem_ball.mp (hu u hx)).le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (coefficient_bound hy ha) (abs_nonneg _)) (hm.nonneg u)
    · rw [integral_mul_const,hm.total,one_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.const_mul (δ*e)) (ae_of_all _ h)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (clock_bound hd hb hs) (by positivity : 0 ≤ δ*e)).trans
    (le_of_eq (by field_simp))

end Flows.Billiards3D.Front.Rotation
