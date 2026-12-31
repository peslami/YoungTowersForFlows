module

public import Flows.Anosov.Records.RecordsNext

/-! # Measurability of waiting times -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

open Filter
variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {C c : ℝ}

/-- Stopping convention.
Assign zero only when no later record occurs. -/
def Stop (h : ℕ → X → ℝ) (cell : ℕ → X → Set X) (n : ℕ) (x : X) (k : ℕ) :=
  Hit h cell n x k ∨ (k = 0 ∧ ¬ ∃ i, Hit h cell n x i)

omit [MeasurableSpace X] in
/-- Existence of a stopping index.
Separate orbits that never reach another record. -/
theorem stop_exists (h : ℕ → X → ℝ) (cell : ℕ → X → Set X) (n : ℕ) (x : X) :
    ∃ k, Stop h cell n x k := by
  by_cases hx : ∃ k, Hit h cell n x k
  · obtain ⟨k,hk⟩ := hx
    exact ⟨k,Or.inl hk⟩
  exact ⟨0,Or.inr ⟨rfl,hx⟩⟩

open Classical in
/-- Delay.
Use the least stopping index. -/
def delay (h : ℕ → X → ℝ) (cell : ℕ → X → Set X) (n : ℕ) (x : X) :=
  Nat.find (stop_exists h cell n x)

/-- Measurable delay.
Use countably many measurable level sets. -/
theorem measurable_delay (hm : ∀ i, MeasurableSet {x | Record h i (cell i x)}) (n : ℕ) :
    Measurable (delay h cell n) := by
  classical
  have hh (k : ℕ) : MeasurableSet {x | Hit h cell n x k} :=
    (MeasurableSet.const _).inter (hm (n+k))
  have hn : MeasurableSet {x | ¬ ∃ i, Hit h cell n x i} := by
    rw [show {x | ¬ ∃ i, Hit h cell n x i} = (⋃ i, {x | Hit h cell n x i})ᶜ by
      ext x; simp]
    exact (MeasurableSet.iUnion hh).compl
  unfold delay
  apply measurable_find
  intro k
  exact (hh k).union ((MeasurableSet.const _).inter hn)

omit [MeasurableSpace X] in
/-- First later record.
Read the actual delay when a later record exists. -/
theorem delay_spec (hx : ∃ k, Hit h cell n x k) :
    Hit h cell n x (delay h cell n x) ∧
      ∀ k, k < delay h cell n x ↔ Late h cell n k x := by
  classical
  have hs : Stop h cell n x (delay h cell n x) := Nat.find_spec (stop_exists h cell n x)
  have hd := hs.resolve_right (fun hn => hn.2 hx)
  refine ⟨hd,fun k => ⟨fun hk => late_iff.mpr fun i hi hh => ?_,fun hl => ?_⟩⟩
  · exact (Nat.find_min (stop_exists h cell n x) (hi.trans_lt hk)) (Or.inl hh)
  exact lt_of_not_ge fun hh => late_iff.mp hl _ hh hd

end Flows.Anosov.Records
