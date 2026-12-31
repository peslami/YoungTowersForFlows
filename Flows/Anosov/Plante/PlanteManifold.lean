module

public import Flows.Anosov.Plante.PlanteHyperbolic

/-! # Differentiable structure of the section -/

@[expose] public section
open Manifold Set Filter Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {b : Chart M} {i : ι} {p : M}

/-- Chosen transverse chart.
Select one chart at each point of the section. -/
def preferred (G : F.Integral) (x : G.level 0) : G.Transverse := (G.transverse x).choose

/-- Membership in the chosen chart.
Use the specification of the selected chart. -/
theorem preferred_mem (G : F.Integral) (x : G.level 0) :
    x ∈ (G.preferred x).chart.source := (G.transverse x).choose_spec

/-- Surface atlas.
Use all transverse charts and the chosen charts at points. -/
@[instance_reducible] def charted (G : F.Integral) : ChartedSpace (ℝ × ℝ) (G.level 0) where
  atlas := range (fun d : G.Transverse => d.chart)
  chartAt x := (G.preferred x).chart
  mem_chart_source := G.preferred_mem
  chart_mem_atlas _ := mem_range_self _

/-- Identity iterate.
Restrict the zero increment identity. -/
theorem moveInt_zero (x : G.level 0) : G.moveInt 0 x = x := by
  apply Subtype.ext
  change G.move ((0:ℤ):ℝ) x.val = x.val
  rw [Int.cast_zero,G.move_zero]

/-- Composition of integer iterates.
Restrict the addition identity to the section. -/
theorem moveInt_add (n m : ℤ) (x : G.level 0) :
    G.moveInt n (G.moveInt m x) = G.moveInt (n+m) x := by
  apply Subtype.ext
  simp only [moveInt,G.move_add,Int.cast_add]

/-- Differentiable surface.
Apply the differentiability of section transitions at zero increment. -/
theorem manifold (G : F.Integral) :
    letI := G.charted
    IsManifold I₂ 1 (G.level 0) := by
  let := G.charted
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨d,rfl⟩ ⟨e,rfl⟩ u hu
  have h₁ : u ∈ d.domain := hu.1.1
  have h₂ : d.point u ∈ e.chart.source := hu.1.2
  have h₃ := d.regular e 0 h₁ (by rwa [moveInt_zero])
  have he : d.transition e 0 = e.chart ∘ d.chart.symm := by
    funext v
    rw [Transverse.transition,moveInt_zero]
    rfl
  rw [he] at h₃
  exact h₃.contDiffWithinAt

/-- Differentiable return iterates.
Apply the transition formula in the chosen local charts. -/
theorem return_smooth (G : F.Integral) (n : ℤ) :
    letI := G.charted
    ContMDiff I₂ I₂ 1 (G.moveInt n) := by
  let := G.charted
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(G.moveInt_continuous n).continuousAt,?_⟩
  let d := G.preferred x
  let e := G.preferred (G.moveInt n x)
  have hx : x ∈ d.chart.source := G.preferred_mem x
  have h₁ : d.chart x ∈ d.domain := d.chart.map_source hx
  have h₂ : G.moveInt n (d.point (d.chart x)) ∈ e.chart.source := by
    rw [show d.point (d.chart x) = x from d.chart.left_inv hx]
    exact G.preferred_mem _
  exact (d.regular e n h₁ h₂).contDiffWithinAt

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
