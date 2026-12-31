module

public import Flows.Anosov.Orientation.OrientationSpatial

/-! # Regularity of the lifted dynamical data -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    [IsManifold I₃ ∞ M] (A : Flow M)

set_option backward.isDefEq.respectTransparency false in
/-- Regularity of the generator.
Lift the coordinate expression for the base generator. -/
theorem generator : ContMDiff I₃ (I₃).tangent 3
    (fun x : Sheet M => (⟨x,field A x⟩ : TangentBundle I₃ (Sheet M))) := by
  intro x
  apply (contMDiffAt_section_iff x).mpr
  have hh := (contMDiffAt_section_iff x.base).mp (A.generator x.base)
  exact hh.comp x (regular_base x)

set_option backward.isDefEq.respectTransparency false in
/-- Lift of a continuous line field.
Lift a local continuous spanning vector. -/
theorem line {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hL : LineField L) :
    ∀ x : Sheet M, ∃ (U : Set (Sheet M)) (v : ∀ y : Sheet M, TangentSpace I₃ y),
      IsOpen U ∧ x ∈ U ∧ ContinuousOn (fun y => (⟨y,v y⟩ : TangentBundle I₃ (Sheet M))) U ∧
      ∀ y ∈ U, v y ≠ 0 ∧ L y.base = Submodule.span ℝ {v y} := by
  intro x
  obtain ⟨U,v,hu,hx,hv,h⟩ := hL x.base
  refine ⟨base ⁻¹' U,fun y => v y.base,hu.preimage projection.continuous,hx,?_,
    fun y hy => h y.base hy⟩
  intro y hy
  have h₁ := hv.continuousAt (hu.mem_nhds (show y.base ∈ U from hy))
  have h₂ := (FiberBundle.continuousAt_section Space y.base).mp h₁
  apply ContinuousAt.continuousWithinAt
  apply (FiberBundle.continuousAt_section Space y).mpr
  exact h₂.comp projection.continuous.continuousAt

end Flows.Anosov.Orientation.Sheet
