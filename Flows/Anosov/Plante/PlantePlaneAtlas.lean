module

public import Flows.Anosov.Plante.PlantePlaneUniform

/-! # Signed transition maps -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {x y z : G.level 0}
section
open Cover
variable (B : G.Cover) (ht : A.TopMixing)

/-- Signed translations.
Apply rigidity of the two coordinate distances to a common neighborhood. -/
theorem Cover.signed (x y : G.level 0) (u v : E)
    (hu : u ∈ (B.centered_chart ht x).source)
    (hv : v ∈ (B.centered_chart ht y).source)
    (he : B.centered_chart ht x u = B.centered_chart ht y v) :
    ∃ s : Sign, ∀ᶠ t in 𝓝 (0:E),
      B.centered_chart ht x (u+t) = B.centered_chart ht y (v+Plane.flip s t) := by
  have hy := B.centered_mem ht hv
  rw [← he] at hy
  obtain ⟨V,hV,h⟩ := B.axis_distance ht (B.centered_mem ht hu) hy
  obtain ⟨s,hs⟩ := Plane.rigid (f := B.atPoint ht x) (g := B.atPoint ht y)
    (mem_of_mem_nhds hV) (h .stable) (h .unstable)
  refine ⟨s,?_⟩
  have ht₁ : Tendsto (fun t => u+t) (𝓝 (0:E)) (𝓝 u) := by
    simpa using (show Continuous (fun t : E => u+t) from continuous_const.add continuous_id).tendsto 0
  have ht₂ : Tendsto (fun t => v+Plane.flip s t) (𝓝 (0:E)) (𝓝 v) := by
    simpa using (show Continuous (fun t : E => v+Plane.flip s t) from
      continuous_const.add (flip_continuous s)).tendsto 0
  filter_upwards [ht₁ ((B.centered_chart ht x).open_source.mem_nhds hu),
    ht₂ ((B.centered_chart ht y).open_source.mem_nhds hv),
    ht₁ ((B.centered_chart ht x).continuousAt hu hV),
    ht₁ ((B.centered_chart ht x).continuousAt hu
      ((B.atPoint ht y).open_source.mem_nhds hy))] with t h₁ h₂ h₃ h₄
  apply (B.atPoint ht y).injOn h₄ (B.centered_mem ht h₂)
  have hd := hs _ h₃
  rw [B.centered_eq ht h₁,B.centered_eq ht hu,he,B.centered_eq ht hv,
    ← add_assoc,add_sub_cancel_left] at hd
  rw [B.centered_eq ht h₂,← add_assoc,← hd,add_sub_cancel]

/-- Centered surface atlas.
Use the common radius and the signed overlap formulas. -/
def Cover.surface : Plane.Centered (G.level 0) where
  chart := B.centered_chart ht
  r := (B.uniform ht).choose
  pos := (B.uniform ht).choose_spec.1
  domain := B.fits ht
  origin := B.center ht
  overlap := B.signed ht

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
