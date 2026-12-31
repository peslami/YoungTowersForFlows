module

public import Flows.Anosov.Orientation.OrientationAction
public import Flows.Anosov.Orientation.OrientationTangent

/-! # Spatial maps and trajectories on the cover -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    (A : Flow M)

/-- Continuity at fixed time.
Restrict the jointly continuous action. -/
theorem continuous_act (t : ℝ) : Continuous (act A t) :=
  (joint A).comp (continuous_const.prodMk continuous_id)

/-- Spatial regularity.
Use the same local expression as the base action. -/
theorem spatial (t : ℝ) : ContMDiff I₃ I₃ 3 (act A t) := by
  intro x
  have hc : ContMDiff I₃ I₃ 3 (base ∘ act A t) := by
    rw [show base ∘ act A t = A.act t ∘ base from funext (act_proj A t)]
    exact (A.spatial t).comp regular_base
  exact contMDiffAt_iff.mpr ⟨(continuous_act A t).continuousAt,(contMDiffAt_iff.mp (hc x)).2⟩

/-- Lifted vector field.
Use the generator at the projected point. -/
def field (x : Sheet M) : TangentSpace I₃ x := A.X x.base

set_option backward.isDefEq.respectTransparency false in
/-- Integral curves upstairs.
Apply the projection derivative to the lifted trajectories. -/
theorem trajectories (x : Sheet M) : IsMIntegralCurve (fun t => act A t x) (field A) := by
  let f (t : ℝ) := act A t x
  have hc : Continuous f := (joint A).comp (continuous_id.prodMk continuous_const)
  have ht : IsMIntegralCurve (base ∘ f) A.X := by
    rw [show base ∘ f = (fun t => A.act t x.base) from funext fun t => act_proj A t x]
    exact A.trajectories _
  exact fun t => ⟨hc.continuousAt,(ht t).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Tangent action under projection.
Differentiate the projection identity. -/
theorem projected_derivative (t : ℝ) (x : Sheet M) (v : TangentSpace I₃ x)
    (P : ∀ y : M, TangentSpace I₃ y → Prop) :
    P (act A t x).base (mfderiv I₃ I₃ (act A t) x v) ↔
      P (A.act t x.base) (mfderiv I₃ I₃ (A.act t) x.base v) := by
  have h := congrArg (fun f : Sheet M → M => P (f x) (mfderiv I₃ I₃ f x v))
    (show base ∘ act A t = A.act t ∘ base from funext (act_proj A t))
  have hb := (regular_base (n := 1) (M := M)).mdifferentiable one_ne_zero
  rw [mfderiv_comp_apply x (hb _) ((spatial A t).mdifferentiable (by decide) _),
    mfderiv_comp_apply x ((A.spatial t).mdifferentiable (by decide) _) (hb _),
    derivative,derivative] at h
  exact iff_of_eq h

end Flows.Anosov.Orientation.Sheet
