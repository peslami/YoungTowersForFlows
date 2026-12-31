import Flows.Billiards3D.Transport.PartsDescendants
import Mathlib.Analysis.Calculus.Rademacher

/-! # Relative derivative of the inverse density above a cosine threshold -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

variable {C σ : ℝ} {c : E2 → ℝ}

/-- Relative derivative on the retained part of a chart.
The absolute Jacobian transports Lebesgue measure from the parent coordinates. -/
theorem Distorted.density (h : Distorted T P ℓ m t C ψ c)
    (hm : P.IsGenStdPairOf T m) (hc : 0 ≤ C) (hs : σ ∈ Ioc (0:ℝ) 1) :
    let ρ := fun u => |(fderiv ℝ ψ u).det|
    ∀ᵐ u ∂volume, u ∈ m.D → σ ≤ c u → 0 < ρ u ∧ DifferentiableAt ℝ ρ u ∧
      ∀ v : E2, |fderiv ℝ ρ u v / ρ u| ≤ 4*C/σ * ‖v‖ := by
  intro ρ
  have hσ := hs.1
  let D := {u ∈ m.D | σ/2 ≤ c u}
  have hl : LipschitzOnWith ⟨4*C/σ,by positivity⟩ (logJac ψ) D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq,dist_eq_norm]
    have h₁ := h.distortion (σ/2) ⟨by positivity,by linarith [hs.2]⟩
      u hu.1 v hv.1 hu.2 hv.2
    have h₂ := (hm.graph.smallLeaf P.a_pos.le).norm_pos_sub_le hv.1 hu.1
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
    change C / (σ/2) * (2 * ‖u-v‖) ≤ 4*C/σ * ‖u-v‖
    exact le_of_eq (by ring)
  filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ := volume)] with u hd
  intro hu hcut
  have hv := hm.graph.mem_nhds hu
  have hd' : D ∈ 𝓝 u := by
    have he := (h.incidence u hu).continuousAt hv
    exact inter_mem hv (he.eventually (le_mem_nhds (show σ/2 < c u by linarith)))
  have hf := (hd (mem_of_mem_nhds hd')).differentiableAt hd'
  have heq : ρ =ᶠ[𝓝 u] fun x => Real.exp (logJac ψ x) := by
    filter_upwards [hv] with x hx
    exact (Real.exp_log (abs_pos.mpr (h.det x hx))).symm
  have hp : 0 < ρ u := abs_pos.mpr (h.det u hu)
  refine ⟨hp,hf.exp.congr_of_eventuallyEq heq,fun v => ?_⟩
  rw [heq.fderiv_eq,hf.hasFDerivAt.exp.fderiv,smul_apply,smul_eq_mul,
    ← show ρ u = Real.exp (logJac ψ u) from heq.self_of_nhds,mul_div_cancel_left₀ _ hp.ne',
    ← Real.norm_eq_abs]
  exact ((fderiv ℝ (logJac ψ) u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ hd' hl) (norm_nonneg _))

end Flows.Billiards3D.Front.Angular.Jacobian
