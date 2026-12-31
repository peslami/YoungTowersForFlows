import Flows.Billiards3D.Transport.WeakSeed
import Flows.Billiards3D.Transport.WeakIntegrals
import Flows.Billiards3D.Transport.WeakReturn
import Flows.Billiards3D.Transport.EndLocalAngularSupport

/-! # Iteration of the signed angular identity on a disk -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
local notation "Label" => E2 × ℝ
variable {D : Disk} {ψ : E2 → ℝ} {κ : ℝ → ℝ} {L C ε q lam A B : ℝ}

set_option maxHeartbeats 800000 in
/-- Propagation of the signed identity.
All tests are evaluated on the retained histories. The correction only
needs to agree with the divergence formula almost everywhere. -/
theorem signed_of_bounds (ha : D.T.Adm D.P) (hd : 0 < D.δ) (he : 0 < D.e)
    (hw : D.θ ∈ Ioo (0:ℝ) 1) (h₀ : width D.δ D.e D.θ 0 ≤ min (1/2) (D.P.κ^2))
    (hε : 0 < ε) (hgeo : OrbitMargin D.T D.P D.F D.τ D.g D.z D.δ D.e ε)
    (hb : ‖D.a‖ ≤ D.e) (hsmall : D.e ≤ 1/4)
    (hr : Regular (ball D.z D.δ) D.τ D.g L)
    (h : Kernels D.z D.δ D.e C D.m ψ κ) (hc : 0 ≤ C) (hk : ContDiff ℝ 1 κ)
    (hm : ContDiff ℝ 1 D.m) (hs : tsupport D.m ⊆ ball D.z D.δ)
    (hj : ∀ k, ∀ p : Label, p.1 ∈ ball D.z D.δ → p.2 ∈ Ioo (0:ℝ) 1 →
      (∀ i < k, D.cut i p ≠ 0) → D.RegularAt k p)
    (hl : ∀ k, ∀ t ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun u => D.Y k (u,t)))
    (hv : ∀ k, Measurable (D.v k))
    (hv' : ∀ k, ∀ᵐ p ∂interiorLabels D.z D.δ, ‖D.v k p‖ ≤ A*D.e*lam^k)
    {b : ℕ → Label → ℝ}
    (hact : Active (χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ) b D.m)
    (hf : ∀ k, Measurable (b k))
    (hbound : ∀ k p, |b k p| ≤ B*Real.sqrt (D.e/D.δ)*q^k)
    (heq : ∀ k, ∀ᵐ p ∂interiorLabels D.z D.δ, b k p = D.Z k p - planeDiv (D.Y k) p) :
    Signed D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ q lam A B D.m κ := by
  refine ⟨b,D.v,hact,hf,hbound,retained_vector hs,hv',?_⟩
  intro n
  induction n with
  | zero =>
    intro j H hh hH _
    exact first_identity h hd hc (by linarith) hb (hb.trans hsmall) hr hk hm hs hh hH
  | succ k ih =>
    intro j H hh hH hx
    obtain ⟨G,hg,hcG,hval,hder⟩ := weighted_angular ha hd he hw h₀ hε hgeo hb (hj k) hh hx
    have hi := ih G hg hcG (fun x hu ht => (hval x hu ht).1)
    refine identity_return (χ := χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ k)
      (l := j) (H := H) (w := D.v (k+1)) hd hi ?_
      (fun p hp => (hact k p hp).1) (heq k) (hl k)
      (fun _ ht _ hu => (active_support he hb hs ht hu).1)
      (fun s _ _ ht _ hu => smooth_label_test ha hd he hw h₀ hε hgeo hb hr hs hh s ht hu)
      ?_ (correction_integrable (D := D) (k := k+1) hd le_rfl hr h.clock (hf k) (hbound k) hh hH)
      (angular_integrable hd le_rfl hr h.clock (hv k) (hv' k) hg hcG)
      (angular_integrable hd le_rfl hr h.clock (hv (k+1)) (hv' (k+1)) hh hH)
    · intro x hn
      obtain ⟨_,ht,hu⟩ := iterate_support hact D.δ D.z D.a κ k x.1 x.2 hn
      exact (hval x hu (closure_minimal (show Function.support κ ⊆ {s | |s| ≤ D.δ}
        from fun s hne => h.interval s hne) (isClosed_le continuous_abs continuous_const) ht)).2
    filter_upwards [(interior_mass D.z hd).2] with p hp s hn
    exact hder p hp.1 hp.2 s (h.interval s hn)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
