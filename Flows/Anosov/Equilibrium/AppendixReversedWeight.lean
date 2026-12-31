module

public import Flows.Anosov.Equilibrium.AppendixMeasuredAtlas

/-! # Reversing the Hölder weight of a product box -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits Flow Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}

/-- Twice exchanged measure.
Two label exchanges and two height reflections act trivially on the chart image. -/
theorem exchange_restore (B : MeasuredBox μ (exchange U)) :
    InBox μ U.b (B.m.map Prod.swap) := by
  let _ := B.finite
  have hz (z : Coordinates) : reverseLabels.symm (reverseLabels.symm z) = z := by
    change (z.1.swap.swap,- -z.2) = z
    rw [neg_neg]
    rfl
  intro S hs hm
  have hi : S ⊆ (exchange (exchange U)).b.target := by
    intro z h
    exact ⟨mem_univ _,mem_univ _,show reverseLabels.symm (reverseLabels.symm z) ∈ U.b.target
      from (hz z).symm ▸ hs h⟩
  rw [← exchange_inside B.inside S hi hm]
  exact congrArg μ (Set.image_congr fun z _ => congrArg U.b.symm (hz z).symm)

/-- Restoring the weight.
The coordinate swap is an isometry for the product metric. -/
theorem weight_restore {β : ℝ} (B : MeasuredBox μ (exchange U))
    (hβ : 0 < β) (h : Weight (labels (exchange U) ×ˢ labels (exchange U)) β B.H) :
    ∃ C : MeasuredBox μ U, Weight (labels U ×ˢ labels U) β C.H := by
  let _ := B.first
  let _ := B.second
  let _ := B.finite
  refine ⟨⟨B.m.map Prod.swap,B.σ,B.ν,inferInstance,B.second,B.first,exchange_restore B,
    B.H ∘ Prod.swap,B.c,B.C,B.vertical,B.horizontal,exchange_density B.density⟩,?_⟩
  apply h.pull hβ (S := labels U ×ˢ labels U) (p := Prod.swap) (fun _ hx => ⟨hx.2,hx.1⟩)
  intro x y
  simp only [Prod.dist_eq,Prod.fst_swap,Prod.snd_swap]
  rw [max_comm]

end Flows.Anosov.Equilibrium
