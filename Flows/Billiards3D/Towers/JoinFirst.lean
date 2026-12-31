import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # The first visit to a measurable set -/

open Set MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Flows.Billiards3D.Section.Visit

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → X} {E : Set X}

omit [MeasurableSpace X] in
/-- Has index. -/
theorem has_index (f : X → X) (E : Set X) (x : X) :
    ∃ n : ℕ, (1 ≤ n ∧ f^[n] x ∈ E) ∨ (n = 0 ∧ ∀ j : ℕ, 1 ≤ j → f^[j] x ∉ E) := by
  by_cases h : ∃ n : ℕ, 1 ≤ n ∧ f^[n] x ∈ E
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  exact ⟨0,Or.inr ⟨rfl,fun j hj he => h ⟨j,hj,he⟩⟩⟩

/-- First index and induced map.
At a point with no positive visit the index is zero and the map fixes that point. -/
def first (f : X → X) (E : Set X) (x : X) : ℕ := Nat.find (has_index f E x)

/-- Induced. -/
def induced (f : X → X) (E : Set X) (x : X) := f^[first f E x] x

omit [MeasurableSpace X] in
/-- First spec. -/
theorem first_spec (f : X → X) (E : Set X) (x : X) :
    (1 ≤ first f E x ∧ induced f E x ∈ E) ∨
      (first f E x = 0 ∧ ∀ j : ℕ, 1 ≤ j → f^[j] x ∉ E) :=
  Nat.find_spec (has_index f E x)

omit [MeasurableSpace X] in
/-- Maps. -/
theorem maps (f : X → X) (E : Set X) : MapsTo (induced f E) E E := by
  intro x hx
  rcases first_spec f E x with h|h
  · exact h.2
  simpa only [induced,h.1,Function.iterate_zero_apply] using hx

omit [MeasurableSpace X] in
/-- First min. -/
theorem first_min {x : X} {n : ℕ} (hn : 1 ≤ n) (hh : f^[n] x ∈ E) :
    1 ≤ first f E x ∧ first f E x ≤ n := by
  refine ⟨?_,Nat.find_min' (has_index f E x) (Or.inl ⟨hn,hh⟩)⟩
  exact ((first_spec f E x).resolve_right fun h => h.2 n hn hh).1

omit [MeasurableSpace X] in
/-- Recognition of the first return. -/
theorem first_eq {x : X} {n : ℕ} (hn : 1 ≤ n) :
    first f E x = n ↔ f^[n] x ∈ E ∧ ∀ i : ℕ, 1 ≤ i → i < n → f^[i] x ∉ E := by
  constructor
  · rintro rfl
    exact ⟨((first_spec f E x).resolve_right (fun h => by omega)).2,
      fun i hi he hh => he.not_ge (first_min hi hh).2⟩
  rintro ⟨h,h'⟩
  obtain ⟨ha,hb⟩ := first_min hn h
  exact le_antisymm hb (le_of_not_gt (fun he => h' _ ha he
    ((first_spec f E x).resolve_right (fun h => by omega)).2))

/-- Measurable first. -/
theorem measurable_first (hf : Measurable f) (he : MeasurableSet E) :
    Measurable (first f E) := by
  apply measurable_find (has_index f E)
  intro n
  simp only [ofPred_or,ofPred_and,ofPred_forall]
  exact ((MeasurableSet.const _).inter ((hf.iterate n) he)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ((hf.iterate j) he).compl))

/-- Measurable induced. -/
theorem measurable_induced (hf : Measurable f) (he : MeasurableSet E) :
    Measurable (induced f E) := by
  have h : Measurable (fun p : X × ℕ => f^[p.2] p.1) :=
    measurable_from_prod_countable_left (fun n => hf.iterate n)
  exact h.comp (measurable_id.prodMk (measurable_first hf he))

/-- The zero convention is exceptional on the base. -/
theorem first_positive [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) (he : MeasurableSet E) :
    ∀ᵐ x ∂μ, x ∈ E → 1 ≤ first f E x := by
  filter_upwards [hf.conservative.ae_mem_imp_frequently_image_mem he.nullMeasurableSet] with x h hx
  obtain ⟨n,hn,hh⟩ := frequently_atTop.mp (h hx) 1
  exact (first_min hn hh).1

end Flows.Billiards3D.Section.Visit
