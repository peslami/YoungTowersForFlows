module

public import Flows.Anosov.Geometry.Model

/-! # Passage times between open sets -/

@[expose] public section
open Set
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Forward transitivity.
Require a nonnegative passage time for every pair of nonempty open sets. -/
def Transitive : Prop :=
  ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ U, A.act t x ∈ V

/-- Topological mixing.
Require passages at every sufficiently large time for the chosen open sets. -/
def TopMixing : Prop :=
  ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∃ x ∈ U, A.act t x ∈ V

end Flows.Anosov.Flow
