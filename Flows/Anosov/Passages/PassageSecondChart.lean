module

public import Flows.Anosov.Passages.PassageSecondRules
public import Flows.Anosov.Geometry.DiskTrajectory

/-! # Regular coordinates for the flow generator -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {x : Coordinates} {η t : ℝ}

/-- Auxiliary chart.
Choose one additional derivative for writing the generator. -/
theorem fourth [IsManifold I₃ 4 M] (p : M) :
    ∃ b : Chart M, p ∈ b.source ∧ Smooth b ∧ ContMDiffOn I₃ Iᶜ 4 b b.source := by
  let c := chartAt Space p
  have hd : Module.finrank ℝ Space = Module.finrank ℝ Coordinates := by
    simp [Space,Coordinates,Module.finrank_prod]
  let e := (LinearEquiv.ofFinrankEq Space Coordinates hd).toContinuousLinearEquiv
  let d := e.toHomeomorph.toOpenPartialHomeomorph
  have hp : p ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffOn I₃ I₃ 4 c c.source := contMDiffOn_chart
  have hc' : ContMDiffOn I₃ I₃ 4 c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiff I₃ Iᶜ 4 d := e.contDiff.contMDiff
  have hd' : ContMDiff Iᶜ I₃ 4 d.symm := e.symm.contDiff.contMDiff
  have hh : ContMDiffOn I₃ Iᶜ 4 (c.trans d) (c.trans d).source :=
    (hd.comp_contMDiffOn hc).mono inter_subset_left
  refine ⟨c.trans d,⟨hp,Set.mem_univ _⟩,⟨hh.of_le (by decide),?_⟩,hh⟩
  refine ContMDiffOn.of_le (n := 4) ?_ (by decide)
  exact hc'.comp hd'.contMDiffOn (fun z hz => hz.2)

/-- Regularity of the local velocity.
Differentiate the auxiliary chart and apply the derivative to the generator. -/
theorem velocity_three (A : Flow M) (hb : Smooth b) (h₄ : ContMDiffOn I₃ Iᶜ 4 b b.source)
    (hx : x ∈ b.target) : ContDiffAt ℝ 3 (velocity A b) x := by
  let := A.smooth
  let p := b.symm x
  have h₁ := hb.2.contMDiffAt (b.open_target.mem_nhds hx)
  have h₂ := A.generator p
  have h₃ : ContMDiffAt (I₃).tangent (Iᶜ).tangent 3 (tangentMap I₃ Iᶜ b)
      (⟨p,A.X p⟩ : TangentBundle I₃ M) :=
    (h₄.contMDiffAt (b.open_source.mem_nhds (b.map_target hx))).contMDiffAt_tangentMap
      (by decide)
  have h : ContMDiff (Iᶜ).tangent Iᶜ 3
      (fun y : TangentBundle Iᶜ Coordinates => (y.2 : Coordinates)) :=
    contMDiff_snd_tangentBundle_modelSpace Coordinates Iᶜ
  exact ((h _).comp x (h₃.comp x (h₂.comp x h₁))).contDiffAt

/-- Transition regularity.
Use the two smooth coordinate maps in succession. -/
theorem chart_three (hb : Smooth b) (hd : Smooth d) (hx : x ∈ b.target)
    (hp : b.symm x ∈ d.source) :
    ContDiffAt ℝ 3 (d ∘ b.symm) x :=
  ((hd.1.contMDiffAt (d.open_source.mem_nhds hp)).comp x
    (hb.2.contMDiffAt (b.open_target.mem_nhds hx))).contDiffAt

end Flows.Anosov.Flow.Normal
