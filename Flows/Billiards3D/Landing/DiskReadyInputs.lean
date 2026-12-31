import Flows.Billiards3D.Landing.DiskSumRead

/-! # Uniform partition and rotation estimates on advanced fronts -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

/-- Disk partition estimate.
Choose the kernel constant before the chart parameters. Each coefficient
includes the area factor from the planar dilation. -/
def DiskPartition : Prop :=
  ∃ C > 0, ∀ (P : Params) (h K R N : ℝ), 0 ≤ K → 1 ≤ R → 0 ≤ N →
    ∃ B > 0, ∀ (ℓ : StdPair) (F : Plane) (f : E3 × E3 → ℝ),
      Centered P ℓ F h → P.IsStdPair ℓ → Lip K ℓ →
      HolderControl (fun y : ℓ.leaf => f y) P.γ N →
      ∀ δ e : ℝ, 0 < δ → δ ≤ 1 → 0 < e → e ≤ 1 →
      ∃ (s : Finset E2) (c : E2 → ℝ) (m : E2 → E2 → ℝ) (ψ : E2 → ℝ) (κ : ℝ → ℝ),
        (∑ z ∈ s, |c z|) ≤ B ∧ (∀ z ∈ s, ball z (R*δ) ⊆ domain F ℓ) ∧
        (∀ z ∈ s, Kernels z δ e C (m z) ψ κ) ∧
        (∀ z ∈ s, ContDiff ℝ 1 κ ∧ ContDiff ℝ 1 (m z) ∧ tsupport (m z) ⊆ ball z δ) ∧
        ∀ g : E3 × E3 → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
          |(∫ x, f x * g x ∂ℓ.meas) - ∑ z ∈ s, c z * ∫ u, m z u * g (ℓ.phase (inv F ℓ u))| ≤
            B*(δ^P.γ + δ*ℓ.bdry)

/-- For Proposition 22.7. Rotation comparison on all selected disks.
Require the estimate before integrating over the angular variable. -/
def DiskTilt {T : Table} (hT : T.FiniteHorizon) (P : Params) (h K C : ℝ) : Prop :=
  ∃ R ε H : ℝ, 1 < R ∧ 0 < ε ∧ 0 < H ∧
    ∀ ℓ, Recent T P ℓ → Lip K ℓ → ∀ F : Plane, Centered P ℓ F h →
    ∀ z δ e, 0 < δ → δ ≤ ε → 0 < e → e ≤ ε*δ → ball z (R*δ) ⊆ domain F ℓ →
    ∀ m ψ κ, Kernels z δ e C m ψ κ → ContDiff ℝ 1 κ → ContDiff ℝ 1 m →
    tsupport m ⊆ ball z δ → ∀ G L, FlowTest (flow hT) L G →
    ∀ t, H ≤ t → ∀ a : E2, ‖a‖ ≤ e →
      |diskRead hT F (delay F ℓ h) (grad F ℓ) z m κ G t a -
        diskRead hT F (delay F ℓ h) (grad F ℓ) z m κ G t 0| ≤ H*L*Real.sqrt (e/δ)

end Flows.Billiards3D.Front.Rotation
