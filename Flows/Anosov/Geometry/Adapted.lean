module

public import Flows.Anosov.Geometry.ChartModel

/-! # Flow boxes adapted to the two strong directions -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Adapted flow box.
The first label is fixed on weak stable plaques and the second
on weak unstable plaques. The last coordinate measures flow time. -/
def Adapted (A : Flow M) (b : Chart M) : Prop :=
  (∃ r s h : ℝ, 0 < r ∧ 0 < s ∧ 0 < h ∧
    b.target = (Ioo (-r) r ×ˢ Ioo (-s) s) ×ˢ Ioo (-h) h) ∧
  ContMDiffOn I₃ 𝓘(ℝ, Coordinates) 1 b b.source ∧
  ContMDiffOn 𝓘(ℝ, Coordinates) I₃ 1 b.symm b.target ∧
  (∀ u t, (u,t) ∈ b.target → b.symm (u,t) = A.act t (b.symm (u,0))) ∧
  ∀ p ∈ b.source,
    (∀ v ∈ A.stable p, (mfderiv I₃ 𝓘(ℝ, Coordinates) b p v).1.1 = 0) ∧
    (∀ v ∈ A.unstable p, (mfderiv I₃ 𝓘(ℝ, Coordinates) b p v).1.2 = 0)

/-- Transverse disk.
Take the section at zero height. -/
def disk (b : Chart M) (u : ℝ × ℝ) := b.symm (u,0)

/-- Cover by flow boxes.
Require an adapted chart at every point. -/
def HasBoxes (A : Flow M) : Prop :=
  ∀ p : M, ∃ b : Chart M, A.Adapted b ∧ p ∈ b.source

end Flows.Anosov.Flow
