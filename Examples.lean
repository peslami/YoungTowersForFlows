import Flows.Billiards3D.CollisionMixing
import Flows.Framework.Criteria.Gauge
import ErgodicTheory.Suspension.PartialReturn

/-! # Boundary cases for displacement and partial return counts -/

open Flows.Framework
open scoped ENNReal

/-! ## The extended gauge on one and two points -/


example (T : Unit → Unit → Unit → Unit → ℝ≥0∞) (d : Unit → Unit → ℝ≥0∞) :
    Flows.Framework.gauge T d () () = 0 := by
  simp [Flows.Framework.gauge]

example : Flows.Framework.gauge (fun (_ _ : Unit) (_ _ : Bool) => ⊤) (fun _ _ => 1) () () = ⊤ := by
  apply top_unique
  unfold Flows.Framework.gauge
  apply le_iSup_of_le true
  apply le_iSup_of_le false
  apply le_iSup_of_le (by decide : true ≠ false)
  simp

/-! ## The last arrival belongs to the tower even when no further departure exists -/

private def lastArrival : Tower.PartialReturn ℕ where
  F := Nat.succ
  r := fun _ => 1
  domain := {0}
  c := 1
  positive := one_pos
  lower := fun _ _ => le_rfl

example (t : ℝ) (ht : 1 ≤ t) : lastArrival.count 0 t = 1 := by
  have h := lastArrival.le_count 0 (zero_le_one.trans ht)
  apply le_antisymm
  · by_contra! hn
    have he := ((h 2).mp hn).1 1 (by decide)
    exact Nat.one_ne_zero he
  · apply (h 1).mpr
    constructor
    · intro j hj
      have hj' : j = 0 := Nat.lt_one_iff.mp hj
      subst j
      rfl
    · simpa [Tower.elapsed,lastArrival]

example (t : ℝ) (ht : 0 ≤ t) : lastArrival.count 1 t = 0 := by
  by_contra hn
  have h := ((lastArrival.le_count 1 ht 1).mp (Nat.one_le_iff_ne_zero.mpr hn)).1 0 (by decide)
  exact Nat.one_ne_zero h

/-! ## Correlations of two periodic collision events -/

open Billiard3D Filter
open scoped Topology

example {T : Table} (hT : T.FiniteHorizon) (A B : Set (E3 × E3))
    (ha : MeasurableSet A) (hb : MeasurableSet B) (pa : IsPeriodic A) (pb : IsPeriodic B) :
    Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B)) :=
  mixing_of_finiteHorizon hT A B ha hb pa pb
