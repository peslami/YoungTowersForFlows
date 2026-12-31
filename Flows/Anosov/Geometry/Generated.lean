module

public import Flows.Anosov.Geometry.Model
public import TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-! # Regularity of an Anosov action from its generator -/

@[expose] public section
open Set Manifold Bundle
open scoped ContDiff
noncomputable section
namespace Flows.Anosov
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- For Theorem B. Smooth dependence from the generator. The supplied
global trajectories identify the maximal curves at every real time.
The maximal flow theorem applies at order three itself. -/
theorem generator_regular [IsManifold I₃ ∞ M]
    (act : ℝ → M → M) (h₀ : ∀ x, act 0 x = x)
    (X : ∀ x : M, TangentSpace I₃ x)
    (hX : ContMDiff I₃ (I₃).tangent 3 (fun x => (⟨x, X x⟩ : TangentBundle I₃ M)))
    (hc : ∀ x, IsMIntegralCurve (fun t => act t x) X) :
    ContMDiff ((I₃).prod I₁) I₃ 3 (fun z : M × ℝ => act z.2 z.1) := by
  have hu : TauCeti.maximalIntegralCurveFlowDomain X = univ := by
    apply eq_univ_of_forall
    intro z
    rw [TauCeti.mem_maximalIntegralCurveFlowDomain,
      (hc z.1).maximalIntegralCurveInterval_eq_univ (h₀ z.1)]
    exact mem_univ _
  have he : (fun z : M × ℝ => maximalIntegralCurve X z.1 z.2) =
      (fun z : M × ℝ => act z.2 z.1) := by
    funext z
    have h := (hc z.1).maximalIntegralCurve_eq (hX.of_le (by decide)) z.2
    change maximalIntegralCurve X (act 0 z.1) z.2 = _ at h
    rwa [h₀] at h
  have hs := TauCeti.contMDiffOn_maximalIntegralCurve (n := 3) (by decide) hX
  rwa [hu,contMDiffOn_univ,he] at hs

/-- For Theorem B. Anosov data for a given action.
The regularity hypothesis concerns the vector field alone. -/
structure Generated (M : Type) [MetricSpace M] [ChartedSpace Space M] where
  compact : CompactSpace M
  connected : ConnectedSpace M
  [smooth : IsManifold I₃ ∞ M]
  [metric : RiemannianBundle (fun x : M => TangentSpace I₃ x)]
  [regular : IsContMDiffRiemannianBundle I₃ ∞ Space (fun x : M => TangentSpace I₃ x)]
  [distance : IsRiemannianManifold I₃ M]
  act : ℝ → M → M
  zero : ∀ x, act 0 x = x
  add : ∀ s t x, act s (act t x) = act (s+t) x
  X : ∀ x : M, TangentSpace I₃ x
  generator : ContMDiff I₃ (I₃).tangent 3 (fun x => (⟨x, X x⟩ : TangentBundle I₃ M))
  trajectories : ∀ x, IsMIntegralCurve (fun t => act t x) X
  nonzero : ∀ x, X x ≠ 0
  stable : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)
  unstable : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)
  stable_line : LineField stable
  unstable_line : LineField unstable
  splitting : ∀ x, stable x ⊔ Submodule.span ℝ {X x} ⊔ unstable x = ⊤
  invariant : ∀ t x v,
    (v ∈ stable x ↔ mfderiv I₃ I₃ (act t) x v ∈ stable (act t x)) ∧
    (v ∈ unstable x ↔ mfderiv I₃ I₃ (act t) x v ∈ unstable (act t x))
  hyperbolic : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
    (∀ v ∈ stable x, ‖mfderiv I₃ I₃ (act t) x v‖ ≤ C * Real.exp (-c*t) * ‖v‖) ∧
    (∀ v ∈ unstable x, ‖mfderiv I₃ I₃ (act (-t)) x v‖ ≤ C * Real.exp (-c*t) * ‖v‖)

/-- For Theorem B. The same action with its derived regularity.
The splitting, hyperbolicity constants and ambient metric are unchanged. -/
def Generated.flow (g : Generated M) : Flow M :=
  let := g.smooth
  let h := generator_regular g.act g.zero g.X g.generator g.trajectories
  { compact := g.compact
    connected := g.connected
    smooth := g.smooth
    metric := g.metric
    regular := g.regular
    distance := g.distance
    act := g.act
    zero := g.zero
    add := g.add
    joint := h.continuous.comp (continuous_snd.prodMk continuous_fst)
    spatial := fun _ => h.comp (contMDiff_id.prodMk contMDiff_const)
    X := g.X
    generator := g.generator
    trajectories := g.trajectories
    nonzero := g.nonzero
    stable := g.stable
    unstable := g.unstable
    stable_line := g.stable_line
    unstable_line := g.unstable_line
    splitting := g.splitting
    invariant := g.invariant
    hyperbolic := g.hyperbolic }

end Flows.Anosov
