import Flows.Billiards3D.Transport.PartsSingle

/-! # Composition of inverse charts with a common distortion constant -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

variable {p : StdPair} {φ : E2 → E2} {c d : E2 → ℝ} {C A s : ℝ}

/-- Logarithm of the absolute inverse determinant under composition. -/
theorem Distorted.log_comp (h : Distorted T P ℓ m s C φ c)
    (g : Distorted T P m p t A ψ d) (hu : u ∈ p.D) :
    logJac (φ ∘ ψ) u = logJac φ (ψ u) + logJac ψ u := by
  have hv := g.mem _ hu
  rw [logJac,det_comp ((h.smooth _ hv).differentiableAt one_ne_zero)
    ((g.smooth _ hu).differentiableAt one_ne_zero),abs_mul,
    Real.log_mul (abs_ne_zero.mpr (h.det _ hv)) (abs_ne_zero.mpr (g.det _ hu))]
  rfl

/-- The minimum recorded cosine controls the composite chart. -/
theorem Distorted.advance (hT : T.Adm P) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Distorted T P ℓ m s C φ c) (g : Distorted T P m p t A ψ d)
    (hC : 0 ≤ C) (hA : P.νs P.a*C + A ≤ C)
    (hp : ∀ u ∈ p.D, ∀ v ∈ p.D,
        ‖m.pos (ψ u)-m.pos (ψ v)‖ ≤ P.νs P.a * ‖p.pos u-p.pos v‖) :
    Distorted T P ℓ p (s+t) C (φ ∘ ψ) (fun u => min (c (ψ u)) (d u)) := by
  refine ⟨fun _ hu => h.mem _ (g.mem _ hu),?_,fun u hu =>
    (h.smooth _ (g.mem _ hu)).comp u (g.smooth _ hu),?_,
    (h.incidence.comp (fun _ hu => (g.smooth _ hu).continuousAt.continuousWithinAt)
      g.mem).inf g.incidence,fun u hu => lt_min (h.pos _ (g.mem _ hu)) (g.pos u hu),?_,?_⟩
  · intro u hu
    rw [g.phase _ hu,h.phase _ (g.mem _ hu),Function.comp_apply,
      Table.flow_add_const hT.const (x := ℓ.phase _) (ℓ.norm_vel _) hs ht]
  · intro u hu
    have hv := g.mem _ hu
    rw [det_comp ((h.smooth _ hv).differentiableAt one_ne_zero)
      ((g.smooth _ hu).differentiableAt one_ne_zero)]
    exact mul_ne_zero (h.det _ hv) (g.det _ hu)
  · intro u hu
    rcases le_total (c (ψ u)) (d u) with hl|hr
    · rw [min_eq_left hl]
      exact (h.record _ (g.mem _ hu)).extend ht
    rw [min_eq_right hr]
    have hg := g.record _ hu
    rw [h.phase _ (g.mem _ hu)] at hg
    exact Recorded.shift hT (ℓ.norm_vel _) hs hg
  intro σ hσ u hu v hv h₁ h₂
  rw [h.log_comp g hu,h.log_comp g hv,add_sub_add_comm]
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp h₁
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp h₂
  have b := h.distortion _ hσ _ (g.mem _ hu) _ (g.mem _ hv) hu₁ hv₁
  have e := b.trans (mul_le_mul_of_nonneg_left (hp _ hu _ hv) (div_nonneg hC hσ.1.le))
  apply (abs_add_le _ _).trans
  apply (add_le_add e (g.distortion _ hσ u hu v hv hu₂ hv₂)).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hA hσ.1.le) (norm_nonneg _))
  ring

end Flows.Billiards3D.Front.Angular.Jacobian
