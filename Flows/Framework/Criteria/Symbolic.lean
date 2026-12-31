module

public import Flows.Framework.Criteria.Backward
public import Mathlib.Topology.MetricSpace.PiNat

/-! # Common prefixes in the symbolic past

The projection can identify distinct sequences. The distance is measured
before projection. A shift-invariant domain can omit any sequences on which
the coding limit fails to exist. -/

@[expose] public section
namespace Flows.Framework

variable {X Y ι H : Type*}

/-- Symbolic presentation. Two distinct sequences
admit a common prefix with length read from their symbolic distance.
The tails on the original stable plaque need not be unique. -/
def CommonPrefixes [MetricSpace H] (B : BranchData X Y ι) (π : H → Y) : Prop :=
  ∀ u v, u ≠ v → ∃ (w : List ι) (y z : Y),
    dist u v = (1 / 2 : ℝ) ^ w.length ∧
    π u = B.prefix w y ∧ π v = B.prefix w z

/-- Projection after a finite prefix. The one-step
coding identity gives the required tail for each finite word. -/
theorem prefix_projection {B : BranchData X Y ι} (π : H → Y)
    (code : H → ℕ → ι) (shift : H → H)
    (hc : ∀ u n, code (shift u) n = code u (n + 1))
    (hp : ∀ u, π u = B.stable (code u 0) (π (shift u)))
    (n : ℕ) (u : H) : π u = B.prefix (pastWord (code u) n) (π (shift^[n] u)) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hw : pastWord (code u) (n+1) = code u 0 :: pastWord (code (shift u)) n := by
      unfold pastWord
      rw [List.ofFn_succ]
      simp only [hc, Fin.val_zero, Fin.val_succ]
    rw [hw, Function.iterate_succ_apply]
    change π u = B.stable (code u 0) (B.prefix _ _)
    rw [← ih (shift u)]
    exact hp u

/-- First difference. The representation of a sequence
by its symbols is injective. No such hypothesis is placed on \`π\`. -/
theorem commonPrefixes_of_code [MetricSpace H] {B : BranchData X Y ι}
    (π : H → Y) (code : H → ℕ → ι) (shift : H → H)
    (hc : ∀ u n, code (shift u) n = code u (n + 1))
    (hp : ∀ u, π u = B.stable (code u 0) (π (shift u)))
    (hd : ∀ u v, u ≠ v → dist u v = (1 / 2 : ℝ) ^ PiNat.firstDiff (code u) (code v)) :
    CommonPrefixes B π := by
  intro u v huv
  let n := PiNat.firstDiff (code u) (code v)
  have hw : pastWord (code u) n = pastWord (code v) n :=
    congrArg List.ofFn (funext fun j : Fin n => PiNat.apply_eq_of_lt_firstDiff j.isLt)
  refine ⟨pastWord (code u) n, π (shift^[n] u), π (shift^[n] v),
    ?_, prefix_projection π code shift hc hp n u, ?_⟩
  · simpa [pastWord, n] using hd u v huv
  · rw [hw]
    exact prefix_projection π code shift hc hp n v

section
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

/-- Symbolic distance on a domain of definition.
The metric is the restriction of the first-difference metric. -/
theorem commonPrefixes_subtype {B : BranchData X Y ι} {A : Set (ℕ → ι)}
    (π : A → Y) (hA : ∀ u : A, (fun n : ℕ => u.val (n + 1)) ∈ A)
    (hp : ∀ u : A, π u = B.stable (u.val 0) (π ⟨_, hA u⟩)) :
    CommonPrefixes B π := by
  apply commonPrefixes_of_code π Subtype.val (fun u => ⟨_, hA u⟩) (fun _ _ => rfl) hp
  intro u v huv
  exact PiNat.dist_eq_of_ne (show u.val ≠ v.val from fun h => huv (Subtype.ext h))

end
end Flows.Framework
