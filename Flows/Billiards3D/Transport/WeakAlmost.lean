import Flows.Billiards3D.Transport.WeakRepresentative

/-! # Signed transport from almost-everywhere estimates -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
local notation "Label" => E2 × ℝ
variable {D : Disk} {U : Bounds} {ψ : E2 → ℝ} {κ : ℝ → ℝ} {C q lam A B : ℝ}

/-- Sufficiency of almost-everywhere estimates.
The bound on the correction is needed only where the next weight is nonzero. -/
theorem Ready.signed (r : D.Ready U)
    (h : Kernels D.z D.δ D.e C D.m ψ κ) (hc : 0 ≤ C) (hk : ContDiff ℝ 1 κ)
    (hm : ContDiff ℝ 1 D.m) (hs : tsupport D.m ⊆ ball D.z D.δ)
    (hj : ∀ k, ∀ p : Label, p.1 ∈ ball D.z D.δ → p.2 ∈ Ioo (0:ℝ) 1 →
      (∀ i < k, D.cut i p ≠ 0) → D.RegularAt k p)
    (hl : ∀ k, ∀ t ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun u => D.Y k (u,t)))
    (hv : ∀ k, Measurable (D.v k)) (hY : ∀ k, Measurable (D.Y k))
    (hZ : ∀ k, Measurable (D.Z k)) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hv' : ∀ k, ∀ᵐ p ∂interiorLabels D.z D.δ, ‖D.v k p‖ ≤ A*D.e*lam^k)
    (he : ∀ k, ∀ᵐ p ∂interiorLabels D.z D.δ, D.weight (k+1) p ≠ 0 →
      |D.Z k p - planeDiv (D.Y k) p| ≤ B*Real.sqrt (D.e/D.δ)*q^k) :
    Signed D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ q lam A B D.m κ := by
  obtain ⟨ε,hε,hgeo⟩ := r.margin
  have hn (k : ℕ) : 0 ≤ B*Real.sqrt (D.e/D.δ)*q^k := by positivity
  obtain ⟨b,hact,hf,hbound,heq⟩ := correction_rep hs hY hZ hl r.radius.1 hn (by
    intro k
    filter_upwards [he k,label_zero_ae r.radius.1 (hY k) (hl k)] with p hp hz
    by_cases hw : D.weight (k+1) p = 0
    · obtain ⟨hy,ht⟩ := zero_flux hw
      rw [ht,hz hy,sub_zero,abs_zero]
      exact hn k
    exact hp hw)
  exact signed_of_bounds r.adm r.radius.1 r.aperture.1 r.decay r.small hε hgeo r.tilt
    (r.aperture.2.trans r.radius.2) r.regular h hc hk hm hs hj hl hv hv' hact hf hbound heq

end Flows.Billiards3D.Front.Rotation.Transport.Disk
