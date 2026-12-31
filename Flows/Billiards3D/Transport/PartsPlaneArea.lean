import Flows.Billiards3D.Transport.PartsFull

/-! # Uniform distortion for descendants of a parametrized front -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

open Rotation
variable {C a b L σ : ℝ} {c w : E2 → ℝ}

/-- Uniform relative derivative for the original plane area.
The bound is independent of the disk radii, depth, stopping time and itinerary. -/
theorem plane_descendants (hT : T.Adm P) {H K : ℝ} (hH : 0 < H) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q p : E2 → E3} {z : E2} {d r : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3},
      Surface P q p z d L → O e3 = p z → r < d →
      (∀ x ∈ ball z d, ‖fderiv ℝ q x‖ ≤ H) →
      (∀ x ∈ ball z d, ∀ y ∈ ball z d, ‖fderiv ℝ q x-fderiv ℝ q y‖ ≤ H*‖x-y‖) →
      let n := patch O q z d r
      T.IsPre P n → Lip K n → ∀ {m : StdPair} {t : ℝ},
      T.Descends P n t m → P.IsGenStdPairOf T m →
      ∃ ψ c A, Distorted T P n m t A ψ c ∧ ∀ σ ∈ Ioc (0:ℝ) 1,
        let ρ := jac (backCoord O q z d ∘ ψ)
        ∀ᵐ u ∂volume, u ∈ m.D → σ ≤ c u → 0 < ρ u ∧ DifferentiableAt ℝ ρ u ∧
          ∀ v : E2, |fderiv ℝ ρ u v / ρ u| ≤ C/σ * ‖v‖ := by
  obtain ⟨A,ha,h⟩ := descendants hT K
  let M := (L/2)⁻¹
  let B := 4*M*(M*(H*M*M))
  have hb : 0 ≤ B := by unfold B M; positivity
  refine ⟨2*B/(H⁻¹^2)+4*A,by positivity,?_⟩
  intro q p z d r O a ho hr hq hq' n hn hK m t hd hm
  obtain ⟨ψ,c,hψ⟩ := h hd hm hK
  have hsub : n.D ⊆ coord O q z '' ball z d :=
    Set.image_mono (ball_subset_ball hr.le)
  have hw := a.jacobian ho hH hq hq'
  have hw' : Weight n.D (jac (backCoord O q z d)) (H⁻¹^2) (2*M^2) B :=
    ⟨fun _ hx => hw.lower _ (hsub hx),fun _ hx => hw.upper _ (hsub hx),
      fun _ hx _ hy => hw.lip _ (hsub hx) _ (hsub hy)⟩
  exact ⟨ψ,c,A,hψ,fun _ hs => hψ.full hT hn hd hm
    (fun _ hx => ((a.inverse ho).2.2 _ (hsub hx)).differentiableAt one_ne_zero)
    hw' (by positivity) hb ha.le hs⟩

end Flows.Billiards3D.Front.Angular.Jacobian
