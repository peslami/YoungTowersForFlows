module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Branches, prefix maps and contraction of the future coordinate -/

@[expose] public section
namespace Flows.Framework
variable {X Y ι : Type*}

/-- Strip data. The two return times are evaluated at
a future in the strip and at a past, respectively. -/
structure BranchData (X Y ι : Type*) where
  shift : X → Y → ℝ
  inverse : ι → X → X
  stable : ι → Y → Y
  timeS : X → ℝ
  timeU : ι → Y → ℝ

/-- Common prefix maps. A word begins with its most
recent strip. The empty word acts by the identity in both coordinates. -/
def BranchData.back (B : BranchData X Y ι) (w : List ι) (x : X) : X :=
  w.foldl (fun z i => B.inverse i z) x

/-- Prefix on the past. Each new strip acts on the
stable coordinate of the earlier point. -/
def BranchData.prefix (B : BranchData X Y ι) (w : List ι) (y : Y) : Y :=
  w.foldr B.stable y

/-- Appending an earlier strip. The next inverse branch acts
on the pair produced at the preceding step. -/
theorem BranchData.back_append (B : BranchData X Y ι) (w : List ι) (i : ι) (x : X) :
    B.back (w ++ [i]) x = B.inverse i (B.back w x) := by
  simp [back, List.foldl_append]

/-- Finite prefix. The first entry is the most
recent strip. -/
def pastWord (u : ℕ → ι) (n : ℕ) := List.ofFn fun j : Fin n => u j

variable {B : BranchData X Y ι} {lam : ℝ} [MetricSpace X]

/-- Contraction of futures. The diameter bound is applied
once, at the original pair of futures. -/
theorem BranchData.back_dist (h0 : 0 ≤ lam) (hd : ∀ x x' : X, dist x x' ≤ 1)
    (hf : ∀ i x x', dist (B.inverse i x) (B.inverse i x') ≤ lam * dist x x')
    (w : List ι) (x x' : X) : dist (B.back w x) (B.back w x') ≤ lam ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simpa [back] using hd x x'
  | append_singleton w i ih =>
    rw [B.back_append, B.back_append, List.length_append, List.length_singleton, pow_succ']
    exact (hf _ _ _).trans (mul_le_mul_of_nonneg_left ih h0)

end Flows.Framework
