module

public import Flows.Anosov.Geometry.Model

/-! # Orientability by compatible signs -/

@[expose] public section
open Set Manifold Bundle
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Orientation of the manifold.
Use local signs that give positive signed transition determinants. -/
def Oriented (_A : Flow M) : Prop :=
  ∃ (U : M → Set M) (s : M → ℝ),
    (∀ x, IsOpen (U x) ∧ x ∈ U x ∧ U x ⊆ (chartAt Space x).source ∧ |s x| = 1) ∧
    ∀ x y z, z ∈ U x → z ∈ U y →
      0 < s x * s y * (fderiv ℝ ((chartAt Space y) ∘ (chartAt Space x).symm)
        (chartAt Space x z)).det

end Flows.Anosov.Flow
