module

public import Flows.Anosov.AdaptedMetric.MetricTime
public import Flows.Anosov.AdaptedMetric.MetricConvolution

/-! # Regularity of pullback coefficients -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open Flows.Anosov.Flow Flow.Normal Charts
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {b : Chart M}
open scoped RealInnerProductSpace

/-- Local matrices need not be symmetric during smoothing. -/
abbrev LocalForm := Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ

/-- Pull back the ambient metric along a fixed flow map
and then through the coordinate parametrization. -/
def coefficients (b : Chart M) (t : ℝ) (x : Coordinates) : LocalForm :=
  letI := A.metric
  let y := b.symm x
  let e : Coordinates →L[ℝ] TangentSpace I₃ (A.act t y) :=
    (A.push t y).comp (mfderiv Iᶜ I₃ b.symm x)
  (innerSL ℝ (E := TangentSpace I₃ (A.act t y))).bilinearComp e e

/-- The value of the local coefficient on the two copies
of the chart vector gives exactly the energy at the chosen time. -/
theorem coefficients_energy (hb : Smooth b) (t : ℝ) (z : T) (hz : z.1 ∈ b.source) :
    coefficients A b t (localPoint b z).1 (localPoint b z).2 (localPoint b z).2 =
      A.tangentEnergy z.1 z.2 t := by
  let := A.metric
  have he (x : Coordinates) (v : Coordinates) :
      coefficients A b t x v v =
        A.tangentEnergy (b.symm x) (mfderiv Iᶜ I₃ b.symm x v) t := by
    exact real_inner_self_eq_norm_sq (A.push t (b.symm x) (mfderiv Iᶜ I₃ b.symm x v))
  rw [he]
  exact congrArg₂ (fun p : M => fun v : Space => A.tangentEnergy p v t)
    (b.left_inv hz) (hb.left hz z.2)

/-- The finite dimensional evaluation criterion applies
also in Euclidean coordinates. -/
theorem operator_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {x : Coordinates} {f : Coordinates → E →L[ℝ] F}
    (h : ∀ v, ContDiffAt ℝ 1 (fun y => f y v) x) : ContDiffAt ℝ 1 f x := by
  let b := Module.finBasis ℝ E
  let e := ((b.constr (M' := F) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 1 (fun y => e.symm (f y)) x := by
    apply contDiffAt_pi.mpr
    intro i
    simpa [e] using h (b i)
  have he : ContDiff ℝ 1 e := e.toContinuousLinearMap.contDiff
  simpa [Function.comp_def] using he.contDiffAt.comp x hc

set_option backward.isDefEq.respectTransparency false in
/-- For each fixed time all coefficients are C¹.
This uses two spatial derivatives and no time-uniform C¹ estimate. -/
theorem coefficients_regular (hb : Smooth b) (t : ℝ) :
    ContDiffOn ℝ 1 (coefficients A b t) b.target := by
  let := A.smooth
  let := A.metric
  let hr : IsContMDiffRiemannianBundle I₃ 1 Space TM := by
    obtain ⟨g,hg,he⟩ := A.regular.exists_contMDiff
    exact ⟨g,hg.of_le (by decide),he⟩
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  refine operator_one fun v => operator_one fun w => ?_
  let X := fun y : Coordinates => A.act t (b.symm y)
  let V := fun u : Coordinates => fun y : Coordinates =>
    A.push t (b.symm y) (mfderiv Iᶜ I₃ b.symm y u)
  have hV (u : Coordinates) : ContMDiffAt Iᶜ (I₃).tangent 1
      (fun y => (⟨X y,V u y⟩ : T)) x := by
    let F := fun y : Coordinates => (⟨y,u⟩ : TangentBundle Iᶜ Coordinates)
    have h₀ : ContMDiffAt Iᶜ (Iᶜ).tangent 1 F x :=
      ((tangent_input (x,u)).of_le (by decide)).comp x
        (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
    have h₁ : ContMDiffAt (Iᶜ).tangent (I₃).tangent 1 (tangentMap Iᶜ I₃ b.symm) (F x) :=
      (hb.2.contMDiffAt (b.open_target.mem_nhds hx)).contMDiffAt_tangentMap (by decide)
    have h₂ : ContMDiffAt (I₃).tangent (I₃).tangent 1 (tangentMap I₃ I₃ (A.act t))
        (tangentMap Iᶜ I₃ b.symm (F x)) :=
      (A.spatial t _).contMDiffAt_tangentMap (by decide)
    exact h₂.comp x (h₁.comp x h₀)
  exact (ContMDiffAt.inner_bundle (b := X) (v := V v) (w := V w)
    (hV v) (hV w)).contDiffAt

end Flows.Anosov.Smoothing
end
