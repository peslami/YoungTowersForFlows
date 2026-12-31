import Flows.Billiards3D.Rotation.SweepLocal

/-! # Real form of the phase density identity -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}


local notation "X" => E3 × E3
variable (F : Plane)


open Flows.Framework Motion
variable {T : Table}


/-- The normalized Lipschitz density for all bounded Borel tests.
The test on the left is integrated over the physical phase space.
The right side uses plane volume at fixed tilt and time and then
integrates in time at fixed tilt, followed by the tilt integral. -/
theorem tilted_density (hT : T.FiniteHorizon) {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ)
    (hi : IncomingWeight z δ e B (fun u a s => m u*ψ a*κ s))
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hr : Regular (ball z δ) τ g L)
    (ht : ∀ u ∈ ball z δ, |τ u| ≤ A) (hd : 3*δ+e+(1+A)*(3*(L*δ+e)) < 1/2)
    (hu : ∀ u, m u ≠ 0 → u ∈ ball z δ)
    (hc : ∀ u ∈ ball z δ, ∀ a, ‖a‖ ≤ e →
      ClearSegment T (front F τ g z a u) (velocity F g a u) δ) :
    ∃ ρ : Phase T → ℝ, HolderControl ρ 1 ((mass T).toReal * (10*(1+(A+1))*(2*(1+L)*B))) ∧
      (∀ p, 0 ≤ ρ p) ∧ (∫ p, ρ p ∂vol hT) = 1 ∧ ∀ t : ℝ, ∀ G : Phase T → ℝ, Measurable G →
        ∀ D : ℝ, (∀ p, |G p| ≤ D) →
        (∫ p, ρ p * G ((flow hT).act t p) ∂vol hT) =
          ∫ a, ψ a * ∫ s, κ s * ∫ u, m u *
            G ((flow hT).act (t-s) (Motion.project hT (front F τ g z a u,velocity F g a u))) := by
  obtain ⟨ρ,hρ,hn,h⟩ := phase_density F hT hi hl ha hr ht hd hc
  have he (t : ℝ) (G : Phase T → ℝ) (hg : Measurable G) (D : ℝ) (hb : ∀ p, |G p| ≤ D) :
      (∫ p, ρ p * G ((flow hT).act t p) ∂vol hT) =
        ∫ a, ψ a * ∫ s, κ s * ∫ u, m u *
          G ((flow hT).act (t-s) (Motion.project hT (front F τ g z a u,velocity F g a u))) := by
    obtain ⟨W,hW,hw⟩ := representative hT F t hr
    exact image_local (W := fun x => (flow hT).act (t-x.2.2) (Motion.project hT
      (front F τ g z x.2.1 x.1,velocity F g x.2.1 x.1))) hm hp hk
      (hρ.continuous zero_lt_one).measurable hn ((flow hT).time t) hW
      (fun u h => hw u (hu u h)) (h t) hg hb
  refine ⟨ρ,hρ,hn,?_,he⟩
  simpa only [mul_one,hm.total,hk.total,hp.total] using
    he 0 (fun _ => 1) measurable_const 1 (fun _ => abs_one.le)

end Flows.Billiards3D.Front.Rotation
