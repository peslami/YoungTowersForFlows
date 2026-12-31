module

public import Flows.Framework.Plaques.UnstableRegular

/-! # Stable and unstable elapsed times before the present return -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)

/-- Preceding stable time. For each inverse step,
evaluate the stable roof at departure. -/
noncomputable def preceding (n : ℕ) :=
  elapsed (backward T.B) (fun p => T.B.timeS (backward T.B p).1) n

/-- For Lemma 5.4. Clock identity. The intermediate shifts cancel at
successive returns on the full invariant set of pasts. -/
theorem preceding_eq (n : ℕ) (p : X × (ℕ → ι)) (hp : p.2 ∈ V.good) :
    preceding (T := T) n p = elapsed tail V.previousTime n p.2 +
      T.B.shift p.1 (V.π p.2) -
      T.B.shift ((backward T.B)^[n] p).1 (V.π ((backward T.B)^[n] p).2) := by
  induction n generalizing p with
  | zero => simp [preceding, elapsed]
  | succ n ih =>
    have h := T.clock (p.2 0) _ (T.strips.inside _ p.1) (V.π (tail p.2))
    rw [T.strips.right, ← V.code _ hp] at h
    have e := ih (backward T.B p) (V.invariant hp)
    unfold preceding at e ⊢
    rw [elapsed, elapsed, e, iterate_succ_apply]
    simp only [backward, previousTime] at *
    linarith

end Realization
end YoungStructure
end Flows.Framework
