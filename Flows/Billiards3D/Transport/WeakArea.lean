import Flows.Billiards3D.Transport.WeakCumulative
import Flows.Billiards3D.Rotation.RotationOrbitRecordedLower

/-! # Logarithmic area distortion up to the current section -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
variable {D : Disk} {U : Bounds} {l : ℝ} {k : ℕ} {ψ : E2 → E2} {m : StdPair}

/-- Recorded incidence at the scale of the last cutoff. -/
theorem Ready.area (r : D.Ready U) (hl : l ∈ Ioo (0:ℝ) 1)
    (h : D.Leaf l k U.K U.M U.C m ψ) :
    ∀ᵐ x ∂volume, x ∈ m.D → (ψ x,l) ∈ D.live (k+1) →
      DifferentiableAt ℝ (jac ψ) x ∧
      ∀ v, |fderiv ℝ (jac ψ) x v / jac ψ x| ≤ U.C*(width D.δ D.e D.θ k)⁻¹*‖v‖ := by
  obtain ⟨_,hε,hgeo⟩ := r.margin
  have hs := (width_le r.radius.1 r.aperture.1 r.decay k).1
  have hp := width_pos r.radius.1 r.aperture.1 r.decay.1 k
  have ht := hs.trans (le_min_iff.mp r.small).1
  filter_upwards [h.density _ ⟨hp,ht.trans (by norm_num)⟩] with x hx hu hv
  rw [show U.C*(width D.δ D.e D.θ k)⁻¹ = U.C / width D.δ D.e D.θ k from (div_eq_mul_inv _ _).symm]
  apply hx hu
  intro t c htime hr
  obtain ⟨hn,hc,ha⟩ := hgeo.rays hε r.tilt (ψ x) hv.1 l (Ioo_subset_Icc_self hl)
  have hb := recorded_lower r.adm hn hc ha r.radius.1 r.aperture.1 r.decay
    (hs.trans r.narrow) (fun j hj => hv.2.2 j (by omega)) htime hr
  have hh := (Real.sqrt_le_iff.mpr ⟨D.P.κ_pos.le,hs.trans (le_min_iff.mp r.small).2⟩)
  exact (Real.mul_self_sqrt hp.le).ge.trans
    ((mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)).trans hb)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
