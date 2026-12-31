import Flows.Billiards3D.Landing.DiskReadyInputs
import Flows.Billiards3D.Landing.HeirPartitionKernels

/-! # Rotation on a disk of prescribed relative radius -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

/-- Rotation at the original kernel scale.
Enlarge the disk before applying the rotation estimate. The aperture,
the time kernel and both observations retain their original scales. -/
theorem disk_tilt_scale {T : Table} {hT : T.FiniteHorizon} {P : Params} {h K : ℝ}
    (ht : ∀ C : ℝ, 0 < C → DiskTilt hT P h K C) {S C : ℝ} (hS : 0 < S) (hC : 0 < C) :
    ∃ R ε H : ℝ, 1 < R ∧ 0 < ε ∧ 0 < H ∧
    ∀ ℓ, Recent T P ℓ → Lip K ℓ → ∀ F : Plane, Centered P ℓ F h →
    ∀ z δ e, 0 < δ → δ ≤ ε → 0 < e → e ≤ ε*δ → ball z (R*δ) ⊆ domain F ℓ →
    ∀ (m : E2 → ℝ) (κ : ℝ → ℝ), UnitWeight m → UnitWeight κ →
    HolderControl m 1 (C/δ^3) → HolderControl κ 1 (C/δ^2) →
    (∀ u, m u ≠ 0 → dist u z ≤ S*δ) → (∀ s, κ s ≠ 0 → |s| ≤ δ) →
    ContDiff ℝ 1 κ → ContDiff ℝ 1 m → ∀ G L, FlowTest (flow hT) L G →
    ∀ t, H ≤ t → ∀ a : E2, ‖a‖ ≤ e →
      |diskRead hT F (delay F ℓ h) (grad F ℓ) z m κ G t a -
        diskRead hT F (delay F ℓ h) (grad F ℓ) z m κ G t 0| ≤ H*L*Real.sqrt (e/δ) := by
  let b := 1+S
  have hb : 1 < b := by unfold b; linarith
  have hb' : 0 < b := zero_lt_one.trans hb
  obtain ⟨D,hD,hd⟩ := Partition.kernels
  let B := (C+D)*b^3
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨R,r,H,hR,hr,hH,hg⟩ := ht B hB
  refine ⟨R*b,min 1 (r/b),H,one_lt_mul_of_lt_of_le hR hb.le,by positivity,hH,?_⟩
  intro ℓ hℓ hk F hF z δ e hδ hδ' he he' hu m κ hm hκ hm' hκ' hs hi hk' hm'' G L hG t htime a ha
  have he₁ := he'.trans (mul_le_of_le_one_left hδ.le (min_le_left _ _))
  have hδ₁ := hδ'.trans (min_le_left _ _)
  have hδ₂ : δ ≤ b*δ := le_mul_of_one_le_left hδ.le hb.le
  have hδ₃ : b*δ ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hb').mp (hδ'.trans (min_le_right _ _))
  have he₂ : e ≤ r*(b*δ) := by
    have hh := (min_le_right 1 (r/b)).trans (div_le_self hr.le hb.le)
    exact he'.trans (mul_le_mul hh hδ₂ hδ.le hr.le)
  have hsub : tsupport m ⊆ ball z (b*δ) := by
    refine Subset.trans (closure_minimal (fun u hx => mem_closedBall.mpr (hs u hx))
      isClosed_closedBall) (closedBall_subset_ball ?_)
    exact mul_lt_mul_of_pos_right (by unfold b; linarith) hδ
  have haux := hd hδ hδ₁ he (he₁.trans hδ₁) z
  have h₁ : C*b^3 ≤ B := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hD.le) (by positivity)
  have h₂ : C*b^2 ≤ B := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb.le (by decide : 2 ≤ 3)) hC.le).trans h₁
  have h₃ : D ≤ B := (le_add_of_nonneg_left hC.le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb.le))
  have hh : Kernels z (b*δ) e B m (Partition.dilate Partition.tile 2 (e/2) 0) κ := by
    refine ⟨hm,haux.angle,hκ,Partition.enlarge hm' ?_,Partition.enlarge haux.angle_bound
      (div_le_div_of_nonneg_right h₃ (by positivity)),Partition.enlarge hκ' ?_,
      fun u hx => hsub (subset_closure hx),haux.cone,fun s hx => (hi s hx).trans hδ₂⟩
    · rw [mul_pow,← div_div]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h₁) (by positivity)
    rw [mul_pow,← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h₂) (by positivity)
  rw [mul_assoc] at hu
  refine (hg ℓ hℓ hk F hF z _ e (by positivity) hδ₃ he he₂ hu m _ κ hh hk' hm'' hsub
    G L hG t htime a ha).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left he.le hδ hδ₂))
    (mul_nonneg hH.le (zero_le_one.trans hG.constant))

end Flows.Billiards3D.Front.Rotation
