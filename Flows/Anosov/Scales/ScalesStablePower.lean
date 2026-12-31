module

public import Flows.Anosov.Scales.ScalesOrdinaryAtlas

/-! # Stable interval estimates -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
variable {σ : Measure ℝ} {J : Set ℝ} {c d : ℝ}

/-- Power upper bound.
Use the full interval for the denominator and reduce the exponent if needed. -/
theorem stable_power (h : IntervalBounds σ J) (hj : Icc c d ⊆ J) (hd : c < d) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ z t : ℝ, z < t → Icc z t ⊆ Icc c d → σ.real (Icc z t) ≤ K*(t-z)^η := by
  obtain ⟨_,e,_,C,_,he,_,hC,h'⟩ := h
  let η := min e 1
  have hη : 0 < η := lt_min he zero_lt_one
  have h₀ : 0 < σ.real (Icc c d) :=
    (h' _ _ ordConnected_Icc ordConnected_Icc Subset.rfl hj
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr hd)).1
  have hw := sub_pos.mpr hd
  refine ⟨η,C*σ.real (Icc c d)/(d-c)^η,hη,min_le_right _ _,by positivity,?_⟩
  intro z t hzt hsub
  have h₁ := (h' _ _ ordConnected_Icc ordConnected_Icc hsub hj
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr hzt)).2.2
  rw [volume_real_Icc_of_le hd.le,volume_real_Icc_of_le hzt.le] at h₁
  have hw' := sub_pos.mpr hzt
  have h₂ : (t-z)/(d-c) ≤ 1 := (div_le_one hw).mpr
    (sub_le_sub (hsub (right_mem_Icc.mpr hzt.le)).2 (hsub (left_mem_Icc.mpr hzt.le)).1)
  have h₃ := (div_le_iff₀ h₀).mp (h₁.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge (div_pos hw' hw) h₂ (show η ≤ e from min_le_left _ _)) hC.le))
  rw [Real.div_rpow hw'.le hw.le] at h₃
  convert h₃ using 1
  ring

end Flows.Anosov.Scales
