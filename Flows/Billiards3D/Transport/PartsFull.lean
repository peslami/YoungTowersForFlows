import Flows.Billiards3D.Transport.PartsWeight

/-! # Area distortion from the plane to an arbitrary descendant -/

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

/-- Relative derivative of the full inverse Jacobian. -/
theorem Distorted.full (h : Distorted T P ℓ m t C ψ c)
    (hT : T.Adm P) (hl : T.IsPre P ℓ) (hd : T.Descends P ℓ t m)
    (hm : P.IsGenStdPairOf T m) {Y : E2 → E2} (hY : ∀ x ∈ ℓ.D, DifferentiableAt ℝ Y x)
    (hw : Weight ℓ.D (jac Y) a b L) (ha : 0 < a) (hL : 0 ≤ L)
    (hc : 0 ≤ C) (hs : σ ∈ Ioc (0:ℝ) 1) :
    let ρ := jac (Y ∘ ψ)
    ∀ᵐ u ∂volume, u ∈ m.D → σ ≤ c u → 0 < ρ u ∧ DifferentiableAt ℝ ρ u ∧
      ∀ v : E2, |fderiv ℝ ρ u v / ρ u| ≤ (2*L/a+4*C)/σ * ‖v‖ := by
  intro ρ
  filter_upwards [h.weight hT hl hd hm hw ha hL,h.density hm hc hs] with u hw' hd'
  intro hu hs'
  obtain ⟨h₁,d₁,b₁⟩ := hw' hu
  obtain ⟨h₂,d₂,b₂⟩ := hd' hu hs'
  have he : ρ =ᶠ[𝓝 u] (jac Y ∘ ψ) * jac ψ := by
    filter_upwards [hm.graph.mem_nhds hu] with x hx
    change |(fderiv ℝ (Y ∘ ψ) x).det| = |(fderiv ℝ Y (ψ x)).det| * |(fderiv ℝ ψ x).det|
    rw [det_comp (hY _ (h.mem _ hx)) ((h.smooth _ hx).differentiableAt one_ne_zero),abs_mul]
  refine ⟨he.self_of_nhds.symm ▸ mul_pos h₁ h₂,(d₁.mul d₂).congr_of_eventuallyEq he,fun v => ?_⟩
  rw [he.fderiv_eq,he.self_of_nhds,relative_product (g := jac ψ) d₁ d₂ h₁ h₂]
  apply (abs_add_le _ _).trans
  refine (add_le_add (b₁ v) (b₂ v)).trans ?_
  rw [← add_mul,add_div]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (le_div_self (by positivity) hs.1 hs.2) le_rfl) (norm_nonneg _)

end Flows.Billiards3D.Front.Angular.Jacobian
