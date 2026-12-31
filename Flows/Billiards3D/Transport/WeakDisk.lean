import Flows.Billiards3D.Transport.WeakDecay

/-! # Signed angular transport with uniform constants -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular

/-- For Lemma 22.11. The disk identity from the displacement estimate.
The two rates are the angular contraction and its quotient by the decay
factor of the cutoffs. The radii and kernels may vary after the constants
have been chosen. -/
theorem signed_disks {U : Bounds} (hw : DisplacementEstimate U) {C : ℝ} (hc : 0 ≤ C) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ ∀ (D : Disk) {ψ : E2 → ℝ} {κ : ℝ → ℝ}, D.Ready U →
      factor U.Q < D.θ → Kernels D.z D.δ D.e C D.m ψ κ → ContDiff ℝ 1 κ →
      ContDiff ℝ 1 D.m → tsupport D.m ⊆ ball D.z D.δ →
      Signed D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ (factor U.Q/D.θ)
        (factor U.Q) X Y D.m κ := by
  obtain ⟨X,hx,hv⟩ := angular_weight U hc
  obtain ⟨Y,hy,hb⟩ := correction_decay hw hc
  refine ⟨X,Y,hx,hy,?_⟩
  intro D ψ κ r _ hk hκ hm hs
  have h := r.measurable hm hs
  exact r.signed hk hc hκ hm hs r.regularAt (fun k => (h k).2.2.2) (fun k => (h k).1)
    (fun k => (h k).2.1) (fun k => (h k).2.2.1)
    (div_nonneg (factor_mem U.Q).1.le r.decay.1.le) hy
    (fun k => .of_forall (hv r hk k)) (hb r hk hm hs)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
