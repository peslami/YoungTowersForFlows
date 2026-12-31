import Flows.Billiards3D.Transport.TransportLocal
import Flows.Billiards3D.Rotation.SmoothChart

/-! # Signed representation of the rotation derivative -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Motion
local notation "Label" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e t θ M : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {hT : T.FiniteHorizon} {G : Phase T → ℝ}

open Smoothing
local notation "J" => (E3 × E3) × ℝ

/-- For Lemma 22.10. Action on smooth tests.
The time coordinate includes the translation by the clock variable.
The angular derivative is integrated over the interior tilts only. -/
def Identity (z : E2) (δ : ℝ) (κ : ℝ → ℝ) (j : Label × ℝ → J)
    (d : Label × ℝ → ℝ) (v : Label → E3) (H : J → ℝ) :=
  Integrable (fun x => d x * H (j x)) ((diskLabels z δ).prod volume) ∧
    (∫ x, d x * H (j x) ∂(diskLabels z δ).prod volume) =
      ∫ x, κ x.2 * angularTest H (j x) (v x.1) ∂(interiorLabels z δ).prod volume

/-- Signed representation at every section.
The vector density includes the normalized area factor and every preceding cutoff. -/
def Signed (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (δ e θ q lam A B : ℝ) (m : E2 → ℝ) (κ : ℝ → ℝ) : Prop :=
  let χ := Guard.χ T P F τ g z a δ e θ
  ∃ (b : ℕ → Label → ℝ) (v : ℕ → Label → E3),
    Active χ b m ∧ (∀ n, Measurable (b n)) ∧
    (∀ n p, |b n p| ≤ B*Real.sqrt (e/δ)*q^n) ∧
    (∀ n p, v n p ≠ 0 → ∀ i < n, χ i p ≠ 0) ∧
    (∀ n, ∀ᵐ p ∂interiorLabels z δ, ‖v n p‖ ≤ A*e*lam^n) ∧
    ∀ n : ℕ, let j := Function.uncurry (liftLabel T P F τ g z a δ n)
      ∀ H : J → ℝ, ContDiff ℝ 1 H → HasCompactSupport H →
      (∀ x : Label × ℝ, (∀ i < n, χ i x.1 ≠ 0) → |x.2| ≤ δ → Smoothing.FlatAt H (j x)) →
        Identity z δ κ j (Function.uncurry (iterate χ b δ z a m κ n)) (v n) H

/-- Uniform estimates on centered incoming disks. -/
def SignedCharts (T : Table) (P : Params) (h L C : ℝ) : Prop :=
  ∃ R ε θ q lam A B : ℝ, 1 < R ∧ 0 < ε ∧ θ ∈ Ioo (0:ℝ) 1 ∧ q ∈ Ioo (0:ℝ) 1 ∧
    lam ∈ Ioo (0:ℝ) 1 ∧ lam ≤ θ*q ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a : E2) (δ e : ℝ)
      (i : Fin T.k) (w : Fin 3 → ℤ), δ ∈ Ioc (0:ℝ) ε → e ∈ Ioc (0:ℝ) (ε*δ) →
      Incoming T P h L F τ g z (R*δ) i w →
      (∃ ℓ, Centered P ℓ F h ∧ ball z (R*δ) ⊆ domain F ℓ ∧ τ = delay F ℓ h ∧ g = grad F ℓ) →
      ∀ m ψ κ, Kernels z δ e C m ψ κ → ContDiff ℝ 1 κ → ContDiff ℝ 1 m →
      tsupport m ⊆ ball z δ → ‖a‖ ≤ e → Signed T P F τ g z a δ e θ q lam A B m κ

end Flows.Billiards3D.Front.Rotation.Transport
