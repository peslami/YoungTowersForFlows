module

public import Flows.Anosov.Equilibrium.EquilibriumActionTangent
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! # The metric in tangent coordinates -/

@[expose] public section
open Set Manifold Filter Bundle MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Flows.Anosov.Flow.Normal
open Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {t : ℝ}

/-- Coordinate energy.
Evaluate the metric on a coordinate vector. -/
def chartEnergy (A : Flow M) (b : Chart M) (z : Coordinates × Coordinates) :=
  A.len (b.symm z.1) (mfderiv Iᶜ I₃ b.symm z.1 z.2) ^ 2

/-- Input to the tangent chart.
Check regularity of the local section. -/
theorem tangent_input :
    ContMDiff Iᵖ (Iᶜ).tangent 2 (fun z : Coordinates × Coordinates =>
      (⟨z.1,z.2⟩ : TangentBundle Iᶜ Coordinates)) := by
  intro z
  have h₁ : ContMDiffAt Iᵖ Iᶜ 2 Prod.fst z := contDiffAt_fst.contMDiffAt
  have h₂ : ContDiffAt ℝ 2 (fun y : Coordinates × Coordinates => y.2) z := contDiffAt_snd
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨h₁,?_⟩
  convert! h₂.contMDiffAt using 1
  funext y
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Energy regularity.
Use the smooth metric and a smooth chart. -/
theorem chart_energy_regular (A : Flow M) (hb : Smooth b) {z : Coordinates × Coordinates}
    (hz : z.1 ∈ b.target) :
    ContDiffAt ℝ 2 (chartEnergy A b) z := by
  let := A.smooth
  let := A.metric
  let hr : IsContMDiffRiemannianBundle I₃ 2 Space (TangentSpace I₃ : M → Type) := by
    obtain ⟨g,hg,he⟩ := A.regular.exists_contMDiff
    exact ⟨g,hg.of_le (by decide),he⟩
  let V := fun y : Coordinates × Coordinates => (⟨y.1,y.2⟩ : TangentBundle Iᶜ Coordinates)
  have h₁ : ContMDiffAt (Iᶜ).tangent (I₃).tangent 2 (tangentMap Iᶜ I₃ b.symm) (V z) :=
    (hb.2.contMDiffAt (b.open_target.mem_nhds hz)).contMDiffAt_tangentMap (by decide)
  let X := fun y : Coordinates × Coordinates => b.symm y.1
  let v := fun y : Coordinates × Coordinates => mfderiv Iᶜ I₃ b.symm y.1 y.2
  have h₂ : ContMDiffAt Iᵖ (I₃).tangent 2
      (fun y => (⟨X y,v y⟩ : TangentBundle I₃ M)) z := h₁.comp z (tangent_input z)
  have h₃ := ContMDiffAt.inner_bundle (b := X) (v := v) (w := v) h₂ h₂
  simp only [real_inner_self_eq_norm_sq] at h₃
  exact h₃.contDiffAt

end Flows.Anosov.Flow.Normal
