import Flows.Billiards3D.Transport.WeakChartArea
import Flows.Billiards3D.Transport.WeakTransfer
import Flows.Billiards3D.Transport.WeakAlmost

/-! # Uniform correction estimate over the full label measure -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard History Angular

/-- Chart estimate for tangential displacement.
The vector field is expressed in the current coordinates. The labels
remain in the initial disk throughout the iteration. -/
def DisplacementEstimate (U : Bounds) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
    ∀ {k : ℕ} {ψ : E2 → E2} {S : Set E2},
      ((k = 0 ∧ ψ = id ∧ S = ball D.z D.δ) ∨ ∃ m, D.Leaf l k U.K U.M U.C m ψ ∧ S = m.D) →
      ∃ W : E2 → E2, (∀ x ∈ S, (ψ x,l) ∈ D.live (k+1) →
        LocalLip W x ∧ D.displacement k (ψ x,l) = fderiv ℝ ψ x (W x)) ∧
      ∀ᵐ x ∂volume, x ∈ S → (ψ x,l) ∈ D.live (k+1) →
        DifferentiableAt ℝ W x ∧ ‖W x‖ ≤ B*D.e*factor U.Q^k ∧
          ‖fderiv ℝ W x‖ ≤ (B*D.e*factor U.Q^k)*(width D.δ D.e D.θ k)⁻¹

set_option maxHeartbeats 800000 in
/-- Decay of the correction on the intermediate tilts.
The area normalization is included in the density. The uniform constant
is chosen before the disk, the aperture and the index. -/
theorem correction_decay {U : Bounds} (h : DisplacementEstimate U) {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk} {φ : E2 → ℝ} {κ : ℝ → ℝ}, D.Ready U →
      Kernels D.z D.δ D.e C D.m φ κ → ContDiff ℝ 1 D.m → tsupport D.m ⊆ ball D.z D.δ →
      ∀ k, ∀ᵐ p ∂interiorLabels D.z D.δ, D.weight (k+1) p ≠ 0 →
        |D.Z k p - planeDiv (D.Y k) p| ≤ B*Real.sqrt (D.e/D.δ)*(factor U.Q/D.θ)^k := by
  obtain ⟨N,hn,hw⟩ := h
  obtain ⟨J,hj,hj'⟩ := kernel_bound U hc
  obtain ⟨L,hl,hl'⟩ := cumulative U
  obtain ⟨F,hf,hf'⟩ := jet_bound U
  let M := max N F
  let A := max 1 (max L U.C)
  have ha : 1 ≤ A := le_max_left _ _
  have ha' : 0 ≤ A := zero_le_one.trans ha
  have hM : 0 ≤ M := hn.trans (le_max_left _ _)
  refine ⟨(7*A+2)*J*M,by positivity,?_⟩
  intro D φ κ r hk hm hs k
  apply r.transfer hm hs
  intro l ht ψ S hS
  obtain ⟨g,hg,hg'⟩ := hw r ht hS
  obtain ⟨hψ,hρ,hat,harea⟩ := r.chart_area ht hS
  filter_upwards [hg',harea,r.flux hm hs ht hψ hρ hg] with x hv hd hb hx hu
  obtain ⟨hr,hd'⟩ := hd hx hu
  obtain ⟨hdg,hg₀,hg₁⟩ := hv hx hu
  obtain ⟨hp,hp'⟩ := hl' r ht (hat x hx) hu
  have he := r.aperture.1
  have hq := (factor_mem U.Q).1
  have hR := (r.width_range k).1
  have hle (b : ℝ) (hbm : b ≤ M) :
      b*D.e*factor U.Q^k ≤ M*D.e*factor U.Q^k := by gcongr
  have hE := (hle N (le_max_left _ _)).trans (le_mul_of_one_le_left (by positivity) ha)
  have hF := (hle F (le_max_right _ _)).trans (le_mul_of_one_le_left (by positivity) ha)
  refine (correction_point (C := A) (E := M*D.e*factor U.Q^k) ht (hb hx hu) hr
    (abs_ne_zero.mpr (hψ.regular _ hx)) ?_ (hj' r hk hm (hat x hx)) ⟨hp,?_⟩ hdg
    (hg₀.trans (hle N (le_max_left _ _))) (hg₁.trans (mul_le_mul_of_nonneg_right hE
      (inv_nonneg.mpr hR.le))) ?_).trans_eq ?_
  · intro v
    exact (hd' v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right L U.C).trans (le_max_right _ _)) (inv_nonneg.mpr hR.le)) (norm_nonneg _))
  · exact hp'.trans (mul_le_mul_of_nonneg_right
      ((le_max_left L U.C).trans (le_max_right _ _)) (inv_nonneg.mpr hR.le))
  · have hu' : (ψ x,l) ∈ D.live k :=
      ⟨hu.1,hu.2.1,fun i hi => hu.2.2 i (by omega)⟩
    exact (hf' r ht hu').trans (mul_le_mul_of_nonneg_right hF (inv_nonneg.mpr hR.le))
  · rw [width,mul_comm D.δ D.e, mul_assoc ((7*A+2)*J*M),
      ← Chart.scale_identity r.radius.1 he r.decay.1 k]
    ring

end Flows.Billiards3D.Front.Rotation.Transport.Disk
