module

public import Flows.Anosov.Plante.PlanteDense

/-! # Dense finitely generated periods under mixing -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow
open Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Period groups at all patches.
Under joint integrability and mixing choose a finite atlas with dense groups. -/
theorem TopMixing.dense_periods (ht : A.TopMixing) (hj : A.JointlyIntegrable) :
    ∃ (ι : Type) (_ : Finite ι) (F : ClockAtlas A ι), ∀ i,
      Dense (F.periods i : Set ℝ) ∧
      ∃ r : ι → ℝ, (∀ j, F.Walk i j (r j)) ∧ (F.values r).Finite ∧
        AddSubgroup.closure (F.values r) = F.periods i := by
  obtain ⟨ι,hi,⟨F⟩⟩ := clock_atlas hj
  have ht' : A.Transitive := by
    intro U V hu hp hv hq
    obtain ⟨T,h⟩ := ht U V hu hp hv hq
    exact ⟨max T 0,le_max_right _ _,h _ (le_max_left _ _)⟩
  refine ⟨ι,hi,F,fun i => ?_⟩
  obtain ⟨r,hr⟩ := F.references ht' i
  exact ⟨F.dense ht i,r,hr,F.finite_values r,F.generated hr⟩

end Flows.Anosov.Flow
