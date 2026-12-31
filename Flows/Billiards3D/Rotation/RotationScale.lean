import Flows.Billiards3D.Rotation.RotationInitial

/-! # Uniform estimates and scale selection for the plane disks -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {P : Params} {U L : ℝ}

/-- Uniform size and variation of position derivatives. -/
theorem derivative_bounds (hU : 0 ≤ U) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a : E2) (d : ℝ),
      Regular (ball z d) τ g L → ‖a‖ ≤ 1/4 →
      (∀ u ∈ ball z d, |time τ z a u| ≤ U) →
      let q := front F τ g z a
      (∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ C) ∧
      ∀ x ∈ ball z d, ∀ y ∈ ball z d, ‖fderiv ℝ q x-fderiv ℝ q y‖ ≤ C*‖x-y‖ := by
  obtain ⟨C,hC,h⟩ := fields U L
  have hz : (0:Data) ∈ box U L := by
    simp [box,region,hU,hl]; norm_num
  have h₀ (x) (hx : x ∈ box U L) : ‖x‖ ≤ 1+U+L := by
    simp only [box,region,mem_prod,mem_closedBall,dist_zero_right] at hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hx
    simp only [Prod.norm_def,max_le_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  let A := C*(1+U+L)+‖dq 0‖
  let B := C*(1+3*L)
  refine ⟨max 1 (max A B),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro F τ g z a d hreg ha ht q
  have hd (x) (hx : x ∈ ball z d) := data_mem F (inside (hreg.small x hx) ha)
    (ht x hx) (hreg.bound x hx)
  have he (x) (hx : x ∈ ball z d) : dq (data F τ g z a x) = fderiv ℝ q x :=
    (data_eq F (inside (hreg.small x hx) ha) (hreg.grad x hx)
      ((hreg.smooth x hx).1.differentiableAt one_ne_zero) z).1
  constructor
  · intro x hx
    have H := (norm_fst_le _).trans (h _ (hd x hx) _ hz)
    rw [sub_zero] at H
    rw [← he x hx]
    apply le_max_of_le_right
    apply le_max_of_le_left
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (H.trans (mul_le_mul_of_nonneg_left (h₀ _ (hd x hx)) hC)) le_rfl)
  · intro x hx y hy
    rw [← he x hx,← he y hy]
    have H := (norm_fst_le _).trans (h _ (hd x hx) _ (hd y hy))
    refine (H.trans (mul_le_mul_of_nonneg_left (hreg.data_gap hx hy ha F z) hC)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (norm_nonneg _)

/-- A common radius for density, size and curvature. -/
theorem thresholds (P : Params) {A : ℝ} (ha : 0 < A) (H C K : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (0:ℝ) ε,
      C*r ≤ P.δ/4 ∧ H*(2*(C*r))^(1-P.γ) ≤ P.c*A ∧
      upper P + K*(4*(C*r))^(1-P.γ) ≤ P.Z := by
  have hg : 0 < 1-P.γ := by linarith [P.γ_lt]
  have ht := (tendsto_id (x := 𝓝 (0:ℝ))).const_mul C
  have h₁ := ht.eventually_le_const (show C*0 < P.δ/4 by linarith [P.δ_pos])
  have h₂ := (((ht.const_mul 2).rpow_const (.inr hg.le)).const_mul H).eventually_le_const
    (show H*(2*(C*0))^(1-P.γ) < P.c*A by simpa [Real.zero_rpow hg.ne'] using mul_pos P.c_pos ha)
  have h₃ := ((((ht.const_mul 4).rpow_const (.inr hg.le)).const_mul K).const_add
    (upper P)).eventually_le_const (show upper P + K*(4*(C*0))^(1-P.γ) < P.Z by
      simpa [Real.zero_rpow hg.ne'] using upper_lt P)
  obtain ⟨ε,he,h⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  exact ⟨ε,he,fun r hr => h (by rw [Real.dist_eq,sub_zero,abs_of_pos hr.1];exact hr.2)⟩

end Flows.Billiards3D.Front.Rotation
