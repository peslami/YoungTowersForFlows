module

public import Flows.Anosov.Geometry.Adapted

/-! # Joint integrability of the strong foliations -/

@[expose] public section
open Manifold Set Filter
open scoped Topology
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- For Lemma 11.3. Joint integrability.
Require a foliation atlas with continuously differentiable leaves
tangent to the sum of the two strong directions. On an overlap each
plaque lies locally in a plaque of the second chart. -/
def JointlyIntegrable (A : Flow M) : Prop :=
  ∃ b : M → Chart M, (∀ x, x ∈ (b x).source) ∧
    (∀ x t,
      let leaf := fun u : ℝ × ℝ => (b x).symm (u,t)
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ 1 leaf {u | (u,t) ∈ (b x).target} ∧
        ∀ u, (u,t) ∈ (b x).target →
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ leaf u).range =
            A.stable (leaf u) ⊔ A.unstable (leaf u)) ∧
    ∀ x y u t, (u,t) ∈ (b x).target → (b x).symm (u,t) ∈ (b y).source →
      ∀ᶠ v in 𝓝 u, (b y ((b x).symm (v,t))).2 = (b y ((b x).symm (u,t))).2

end Flows.Anosov.Flow
