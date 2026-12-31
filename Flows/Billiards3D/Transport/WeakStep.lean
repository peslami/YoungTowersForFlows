import Flows.Billiards3D.Transport.WeakZero
import Flows.Billiards3D.Transport.TransportSigned

/-! # Cancellation of the tangential derivative at each return -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "Label" => E2 × ℝ
variable {z : E2} {δ : ℝ} {V : Label → E2}

/-- Cancellation at fixed tilt and time.
Only the sum of the two differentiated terms needs to be integrable
jointly in the labels. -/
theorem cancel_plane {b : ℝ} {A F : E2 → ℝ}
    (hl : LocallyLipschitz (fun u => V (u,b)))
    (hs : tsupport (fun u => V (u,b)) ⊆ ball z δ)
    (ha : ∀ x ∈ tsupport (fun u => V (u,b)), ContDiffAt ℝ 1 A x)
    (hi : Integrable F (planeLabels z δ))
    (he : ∀ᵐ x ∂planeLabels z δ,
      F x = fderiv ℝ A x (V (x,b)) + planeDiv V (x,b) * A x) :
    (∫ x, F x ∂planeLabels z δ) = 0 := by
  let Y := fun u => V (u,b)
  have hk : HasCompactSupport Y :=
    (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  obtain ⟨β,hβ,hc,hg⟩ := localize_test hk ha
  obtain ⟨C,hC⟩ := hβ.continuous.bounded_above_of_compact_support hc
  have hd := (divergence_integrable isOpen_univ hl.locallyLipschitzOn).integrableOn_compact_subset
    (subset_univ _) (isCompact_closedBall z δ)
  have hj : Integrable (fun x => divergence Y x * β x) (planeLabels z δ) :=
    ((hd.mono_set ball_subset_closedBall).integrable.mul_bdd
      hβ.continuous.aestronglyMeasurable (.of_forall hC)).smul_measure ENNReal.ofReal_ne_top
  have hp : ∀ᵐ x ∂planeLabels z δ, planeDiv V (x,b) = divergence Y x :=
    Measure.ae_smul_measure (ae_restrict_of_ae
      ((planeDiv_ae isOpen_univ hl.locallyLipschitzOn).mono fun x h => h (mem_univ x))) _
  have eq : (fun x => F x - divergence Y x * β x) =ᵐ[planeLabels z δ]
      (fun x => fderiv ℝ β x (Y x)) := by
    filter_upwards [he,hp] with x hx hy
    rw [hx,hy]
    by_cases h : x ∈ tsupport Y
    · rw [(hg x h).eq_of_nhds,(hg x h).fderiv_eq,add_sub_cancel_right]
    have hz := image_eq_zero_of_notMem_tsupport h
    simp [show V (x,b) = 0 from hz,hz,divergence_zero h]
  have h := (integral_congr_ae eq).trans (disk_parts hl hk hs (fun _ _ => hβ.contDiffAt))
  rw [integral_sub hi hj] at h
  linarith

/-- Cancellation after time translation.
The differentiation takes place only in the two initial plane coordinates. -/
theorem cancel_clock {A F : Label × ℝ → ℝ} {κ : ℝ → ℝ} (hd : 0 < δ)
    (hl : ∀ b ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun u => V (u,b)))
    (hs : ∀ b ∈ Ioo (0:ℝ) 1, tsupport (fun u => V (u,b)) ⊆ ball z δ)
    (ha : ∀ s, κ s ≠ 0 → ∀ b ∈ Ioo (0:ℝ) 1, ∀ x ∈ tsupport (fun u => V (u,b)),
      ContDiffAt ℝ 1 (fun u => A ((u,b),s)) x)
    (hi : Integrable F ((interiorLabels z δ).prod volume))
    (he : ∀ᵐ p ∂interiorLabels z δ, ∀ s, F (p,s) = κ s *
      (fderiv ℝ (fun u => A ((u,p.2),s)) p.1 (V p) + planeDiv V p * A (p,s))) :
    (∫ x, F x ∂(interiorLabels z δ).prod volume) = 0 := by
  let _ := plane_finite z hd
  unfold interiorLabels at *
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_left_ae] with s hj
  rw [integral_prod_symm _ hj]
  apply integral_eq_zero_of_ae
  have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  filter_upwards [hj.prod_left_ae,hh,ae_restrict_mem measurableSet_Ioo] with b hb hx hmem
  by_cases h : κ s = 0
  · apply integral_eq_zero_of_ae
    filter_upwards [hx] with u hu
    exact (hu s).trans (mul_eq_zero_of_left h _)
  have hc := cancel_plane (hl b hmem) (hs b hmem) (ha s h b hmem) (hb.const_mul (κ s)⁻¹)
    (by
      filter_upwards [hx] with u hu
      exact (congrArg ((κ s)⁻¹ * ·) (hu s)).trans (inv_mul_cancel_left₀ h _))
  rw [integral_const_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero h)

end Flows.Billiards3D.Front.Rotation.Transport
