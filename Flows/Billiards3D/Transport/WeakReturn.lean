import Flows.Billiards3D.Transport.WeakCost

/-! # The signed recurrence for a differentiable test -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ

variable {z : E2} {δ : ℝ} {Y : Label → E2} {v w : Label → E3}
    {κ : ℝ → ℝ} {j l : Label × ℝ → J} {G H : J → ℝ}
    {d : Label × ℝ → ℝ} {χ b Z : Label → ℝ}

set_option maxHeartbeats 600000 in
/-- One signed return.
The correction subtracts the angular derivative of the cutoff and adds
the planar divergence. Both terms use the original area measure. -/
theorem identity_return (hd : 0 < δ) (h : Identity z δ κ j d v G)
    (hg : ∀ x, d x ≠ 0 → G (j x) = χ x.1 * H (l x))
    (hb : ∀ p, b p ≠ 0 → p.2 ∈ Ioo (0:ℝ) 1)
    (he : ∀ᵐ p ∂interiorLabels z δ, b p = Z p - planeDiv Y p)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun u => Y (u,t)))
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, tsupport (fun u => Y (u,t)) ⊆ ball z δ)
    (ha : ∀ s, κ s ≠ 0 → ∀ t ∈ Ioo (0:ℝ) 1, ∀ x ∈ tsupport (fun u => Y (u,t)),
      ContDiffAt ℝ 1 (fun u => H (l ((u,t),s))) x)
    (hp : ∀ᵐ p ∂interiorLabels z δ, ∀ s, κ s ≠ 0 →
      angularTest G (j (p,s)) (v p) = angularTest H (l (p,s)) (w p) +
        Z p * H (l (p,s)) + fderiv ℝ (fun u => H (l ((u,p.2),s))) p.1 (Y p))
    (hi : Integrable (fun x => b x.1 * κ x.2 * H (l x)) ((diskLabels z δ).prod volume))
    (hv : Integrable (fun x => κ x.2 * angularTest G (j x) (v x.1))
      ((interiorLabels z δ).prod volume))
    (hw : Integrable (fun x => κ x.2 * angularTest H (l x) (w x.1))
      ((interiorLabels z δ).prod volume)) :
    Identity z δ κ l (fun x => χ x.1 * d x - b x.1 * κ x.2) w H := by
  have eq : (fun x => (χ x.1 * d x - b x.1 * κ x.2) * H (l x)) =
      (fun x => d x * G (j x) - b x.1 * κ x.2 * H (l x)) := by
    funext x
    by_cases hx : d x = 0
    · simp [hx]
    rw [hg x hx]
    ring
  obtain ⟨hc,ht⟩ := interior_cost hd hi fun p s hn =>
    hb p (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hz := cancel_clock (A := fun x => H (l x)) hd hl hs ha ((hv.sub hc).sub hw) (by
    filter_upwards [he,hp] with p h₁ h₂ s
    simp only [Pi.sub_apply]
    by_cases hk : κ s = 0
    · simp [hk]
    rw [h₂ s hk,h₁]
    ring)
  simp only [Pi.sub_def] at hz
  erw [integral_sub (hv.sub hc) hw,integral_sub hv hc,sub_eq_zero] at hz
  unfold Identity
  rw [eq]
  refine ⟨h.1.sub hi,?_⟩
  rw [integral_sub h.1 hi,h.2,ht]
  exact hz

end Flows.Billiards3D.Front.Rotation.Transport
